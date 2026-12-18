-- Prove2me | Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestPositiveLevelsKappa
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestPositiveLevelsKappa
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:01:01.882563+00:00
-- url     : https://prove2.me/theorems/2411575f-2b36-529b-a16f-4fda070e0e32
-- title:
--   Lift Test Positive Levels Kappa
-- statement:
--   Definitions and structural lemmas for Lift Test Positive Levels Kappa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftTestPositiveLevelsKappa.lean

import Mathlib
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_41.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeClose
import Definitions.hex_6e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelWFormsEqPrincipalForms
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelWOrthogonalSumOfParts
import Definitions.hex_6a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesLiftDataStatement
import Definitions.hex_bd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesUnitEquivStatement
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertJunkColIn3
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn
namespace GlobalTheory.Stage3
end GlobalTheory.Stage3


