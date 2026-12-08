-- Prove2me | Definitions.hex_82.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormulaStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:37:51.697479+00:00
-- url     : https://prove2.me/theorems/82edd9a8-c41d-5a99-8744-0a80eef34465
-- title:
--   Fock Bargmann Reproducing Formula Statement
-- statement:
--   Definitions and structural lemmas for Fock Bargmann Reproducing Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockBargmannReproducingFormulaStatement.lean

import Mathlib
import Definitions.hex_ff.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormula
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


