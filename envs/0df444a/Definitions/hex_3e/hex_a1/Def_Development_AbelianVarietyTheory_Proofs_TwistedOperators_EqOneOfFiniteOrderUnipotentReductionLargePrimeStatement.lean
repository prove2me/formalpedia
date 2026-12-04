-- Prove2me | Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:39:01.829566+00:00
-- url     : https://prove2.me/theorems/3ea13d5f-d0b1-50ce-b289-f8bae2458342
-- title:
--   Eq One Of Finite Order Unipotent Reduction Large Prime Statement
-- statement:
--   Definitions and structural lemmas for Eq One Of Finite Order Unipotent Reduction Large Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement.lean

import Mathlib
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrime
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


