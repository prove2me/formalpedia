-- Prove2me | Definitions.hex_fc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseGood
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseGood
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:11:58.033567+00:00
-- url     : https://prove2.me/theorems/fccb697f-f332-5dd7-a06a-decfc44586d5
-- title:
--   Polynomial Fock Dense Good
-- statement:
--   Definitions and structural lemmas for Polynomial Fock Dense Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDenseGood.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquations
import Definitions.hex_b4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTriplePolynomialFockStableMulTraceLinear
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracePairingArchimedeanVarsNondegenerateRight
import Definitions.hex_38.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaSmoothFamilyComplexGaussiansStatement
import Definitions.hex_51.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroGaussianVectorStatement
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_9e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatibleStatement
import Definitions.hex_6d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleEqTopOfGaussianMemDerivStableStatement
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
namespace GlobalTheory.PolDense
open GlobalTheory.GaussFockJ GlobalTheory.ThK.EvAt0.PolD
end GlobalTheory.PolDense


