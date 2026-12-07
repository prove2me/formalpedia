-- Prove2me | Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianConjMonomialMomentEqTaylorCoefficientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianConjMonomialMomentEqTaylorCoefficientStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T22:30:52.927353+00:00
-- url     : https://prove2.me/theorems/44900870-c657-5879-99dd-152e9b7baf57
-- title:
--   Gaussian Conj Monomial Moment Eq Taylor Coefficient Statement
-- statement:
--   Definitions and structural lemmas for Gaussian Conj Monomial Moment Eq Taylor Coefficient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianConjMonomialMomentEqTaylorCoefficientStatement.lean

import Mathlib
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianConjMonomialMomentEqTaylorCoefficient
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)


