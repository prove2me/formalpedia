-- Prove2me | Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDense
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDense
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:12:01.508987+00:00
-- url     : https://prove2.me/theorems/d44ce058-583b-5d20-9ec6-f6e7cde3d10b
-- title:
--   Polynomial Fock Dense
-- statement:
--   Definitions and structural lemmas for Polynomial Fock Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDense.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTriplePolynomialFockStableMulTraceLinear
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracePairingArchimedeanVarsNondegenerateRight
import Definitions.hex_51.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroGaussianVectorStatement
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_55.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDenseStatement
import Definitions.hex_7e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRealLiftExpansionStatement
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
namespace GlobalTheory.PolDenseGood
end GlobalTheory.PolDenseGood


