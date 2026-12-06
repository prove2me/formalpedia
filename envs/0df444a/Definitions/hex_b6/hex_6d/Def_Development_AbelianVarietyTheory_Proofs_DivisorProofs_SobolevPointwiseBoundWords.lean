-- Prove2me | Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevPointwiseBoundWords
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevPointwiseBoundWords
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:49:26.320182+00:00
-- url     : https://prove2.me/theorems/b66d872a-f7f9-5772-8ad7-47c42ef26d22
-- title:
--   Sobolev Pointwise Bound Words
-- statement:
--   Definitions and structural lemmas for Sobolev Pointwise Bound Words, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevPointwiseBoundWords.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntervalIntegralLeMulIntervalIntegralSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
namespace GlobalTheory.SliceSob
section General
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
noncomputable def dw (l : List V) (g : V → ℂ) : V → ℂ :=
  l.foldr (fun e u y => fderiv ℝ u y e) g
end General
open GlobalTheory.SobClass
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.SliceSob


