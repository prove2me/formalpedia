-- Prove2me | Definitions.hex_ff.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormula
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormula
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:00:47.685534+00:00
-- url     : https://prove2.me/theorems/ff717314-9227-56ac-96c1-e89ae00356a6
-- title:
--   Fock Bargmann Reproducing Formula
-- statement:
--   Definitions and structural lemmas for Fock Bargmann Reproducing Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockBargmannReproducingFormula.lean

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianConjMonomialMomentEqTaylorCoefficientStatement
import Definitions.hex_a0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumFinsuppProdPowDivFactorialExpStatement
import Definitions.hex_36.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTaylorSeriesDerivAtOriginCoordinateSpaceStatement
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableGaussianExpLinearNormTermComplexMatrixStatement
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
namespace GlobalTheory.FockRepr
end GlobalTheory.FockRepr


