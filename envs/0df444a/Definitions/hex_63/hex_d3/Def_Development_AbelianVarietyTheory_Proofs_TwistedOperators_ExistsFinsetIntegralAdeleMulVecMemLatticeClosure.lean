-- Prove2me | Definitions.hex_63.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetIntegralAdeleMulVecMemLatticeClosure
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetIntegralAdeleMulVecMemLatticeClosure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:38:39.551027+00:00
-- url     : https://prove2.me/theorems/63d3f92c-fa2c-5ba4-a8a9-b3f3eab83db9
-- title:
--   Exists Finset Integral Adele Mul Vec Mem Lattice Closure
-- statement:
--   Definitions and structural lemmas for Exists Finset Integral Adele Mul Vec Mem Lattice Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinsetIntegralAdeleMulVecMemLatticeClosure.lean

import Mathlib
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchFiniteSetVacuum
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_ed.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankAlgebraicDataSchrodingerModelLeAleph0
import Definitions.hex_17.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulMemLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
namespace GlobalTheory.AdelicLatticeIntegral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.AdelicLatticeIntegral
namespace GlobalTheory.AdelicLatticeIntegral
end GlobalTheory.AdelicLatticeIntegral


