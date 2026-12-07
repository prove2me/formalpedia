-- Prove2me | Definitions.hex_7a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarMeasureUnfold
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarMeasureUnfold
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:26.14791+00:00
-- url     : https://prove2.me/theorems/7a11592d-9fa4-5b3c-8165-c06d1867262b
-- title:
--   Config AHaar Measure Unfold
-- statement:
--   Definitions and structural lemmas for Config AHaar Measure Unfold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarMeasureUnfold.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzEvalEqual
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
noncomputable section
namespace GlobalTheory.ConeRatPtMeas
open GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall GlobalTheory.ConeIdeleMeas
end GlobalTheory.ConeRatPtMeas
end


