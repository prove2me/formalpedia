-- Prove2me | Definitions.hex_b9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockRealPointTransportContinuousIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockRealPointTransportContinuousIntegralStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T22:29:09.140386+00:00
-- url     : https://prove2.me/theorems/b920819f-90e2-5b8c-a45a-c86303b10594
-- title:
--   Fock Real Point Transport Continuous Integral Statement
-- statement:
--   Definitions and structural lemmas for Fock Real Point Transport Continuous Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockRealPointTransportContinuousIntegralStatement.lean

import Mathlib
import Definitions.hex_6f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockRealPointTransportContinuousIntegral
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


