-- Prove2me | Definitions.hex_79.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusInfConjLeSpanTypePrimesProduct
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusInfConjLeSpanTypePrimesProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:58:14.265884+00:00
-- url     : https://prove2.me/theorems/79c36207-f57e-5799-8a54-b635589a4c9c
-- title:
--   Modulus Inf Conj Le Span Type Primes Product
-- statement:
--   Definitions and structural lemmas for Modulus Inf Conj Le Span Type Primes Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModulusInfConjLeSpanTypePrimesProduct.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ModulConj
open Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit
end GlobalTheory.ModulConj
namespace GlobalTheory.ModulConj
open Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit
end GlobalTheory.ModulConj


