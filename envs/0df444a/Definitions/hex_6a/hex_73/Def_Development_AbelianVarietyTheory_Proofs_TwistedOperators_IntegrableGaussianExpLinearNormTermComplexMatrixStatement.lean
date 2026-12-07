-- Prove2me | Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableGaussianExpLinearNormTermComplexMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableGaussianExpLinearNormTermComplexMatrixStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T22:31:28.179693+00:00
-- url     : https://prove2.me/theorems/6a736c1d-70e8-51ae-b426-a4a653f6d933
-- title:
--   Integrable Gaussian Exp Linear Norm Term Complex Matrix Statement
-- statement:
--   Definitions and structural lemmas for Integrable Gaussian Exp Linear Norm Term Complex Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableGaussianExpLinearNormTermComplexMatrixStatement.lean

import Mathlib
import Definitions.hex_cc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableGaussianExpLinearNormTermComplexMatrix
import Mathlib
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


