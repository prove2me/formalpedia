-- Prove2me | Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationHaarIntegralUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationHaarIntegralUnfolding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T05:49:14.735645+00:00
-- url     : https://prove2.me/theorems/8816887f-4a08-5702-87aa-0c813ddd1e22
-- title:
--   Doubling Configuration Haar Integral Unfolding
-- statement:
--   Definitions and structural lemmas for Doubling Configuration Haar Integral Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingConfigurationHaarIntegralUnfolding.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationHaarUnfoldingSecondStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingStatement
import Definitions.hex_e9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasureStatement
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
namespace GlobalTheory.IwasawaUnfold
end GlobalTheory.IwasawaUnfold


