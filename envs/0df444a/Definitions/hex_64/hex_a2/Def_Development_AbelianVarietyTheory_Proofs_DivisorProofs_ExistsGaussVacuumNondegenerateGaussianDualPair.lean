-- Prove2me | Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussVacuumNondegenerateGaussianDualPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussVacuumNondegenerateGaussianDualPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:18:41.38354+00:00
-- url     : https://prove2.me/theorems/64a268ce-a38e-5393-85c8-3357d405215f
-- title:
--   Exists Gauss Vacuum Nondegenerate Gaussian Dual Pair
-- statement:
--   Definitions and structural lemmas for Exists Gauss Vacuum Nondegenerate Gaussian Dual Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaussVacuumNondegenerateGaussianDualPair.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquations
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Definitions.hex_6f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPairStatement
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelFockFormOfComplexStructureStatement
import Definitions.hex_a9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzCexpNegFormStatement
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
open scoped Classical
noncomputable section
namespace GlobalTheory.GaussVacPair
open GlobalTheory.GaussFockJ GlobalTheory.ThK.EvAt0.PolD
end GlobalTheory.GaussVacPair


