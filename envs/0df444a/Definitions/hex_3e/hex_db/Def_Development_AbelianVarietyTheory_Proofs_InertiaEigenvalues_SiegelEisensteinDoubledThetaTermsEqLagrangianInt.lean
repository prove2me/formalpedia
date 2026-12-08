-- Prove2me | Definitions.hex_3e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelEisensteinDoubledThetaTermsEqLagrangianInt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelEisensteinDoubledThetaTermsEqLagrangianInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T00:04:54.870359+00:00
-- url     : https://prove2.me/theorems/3edb5b51-d99f-5233-a42e-b9ee5d24ca90
-- title:
--   Siegel Eisenstein Doubled Theta Terms Eq Lagrangian Int
-- statement:
--   Definitions and structural lemmas for Siegel Eisenstein Doubled Theta Terms Eq Lagrangian Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelEisensteinDoubledThetaTermsEqLagrangianInt.lean

import Mathlib
import Definitions.hex_4f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DblApply
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_dc.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntegrandPeriodic
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_04.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilDoublingProductRationalTranslateEqFramStatement
import Definitions.hex_48.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralHermitianAdjointCovolOnePeriodicEqStatement
import Definitions.hex_99.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDoubledLagrangianOfRationalUnitaryFrameStatement
import Definitions.hex_d0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianEqIffSiegelParabolicCosetStatement
import Definitions.hex_4a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWittStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SWLagTerms
variable {D : D7}
end GlobalTheory.SWLagTerms
end


