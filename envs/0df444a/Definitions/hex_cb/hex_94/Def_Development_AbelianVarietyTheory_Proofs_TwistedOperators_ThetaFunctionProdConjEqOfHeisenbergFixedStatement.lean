-- Prove2me | Definitions.hex_cb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionProdConjEqOfHeisenbergFixedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionProdConjEqOfHeisenbergFixedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:05:16.179064+00:00
-- url     : https://prove2.me/theorems/cb9408f5-d581-5b31-ab3d-afb757fba0e6
-- title:
--   Theta Function Prod Conj Eq Of Heisenberg Fixed Statement
-- statement:
--   Definitions and structural lemmas for Theta Function Prod Conj Eq Of Heisenberg Fixed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaFunctionProdConjEqOfHeisenbergFixedStatement.lean

import Mathlib
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionProdConjEqOfHeisenbergFixed
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar


