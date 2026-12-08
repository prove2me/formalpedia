-- Prove2me | Definitions.hex_74.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBargmannEqZeroOfMomentsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBargmannEqZeroOfMomentsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:35:28.802479+00:00
-- url     : https://prove2.me/theorems/74437d0f-d975-5292-b1b8-53ffae0c12d1
-- title:
--   Integral Bargmann Eq Zero Of Moments Statement
-- statement:
--   Definitions and structural lemmas for Integral Bargmann Eq Zero Of Moments Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralBargmannEqZeroOfMomentsStatement.lean

import Mathlib
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBargmannEqZeroOfMoments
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


