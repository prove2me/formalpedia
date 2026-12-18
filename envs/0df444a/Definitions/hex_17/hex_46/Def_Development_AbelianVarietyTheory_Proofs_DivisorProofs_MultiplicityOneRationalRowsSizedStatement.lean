-- Prove2me | Definitions.hex_17.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneRationalRowsSizedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneRationalRowsSizedStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:30:40.844484+00:00
-- url     : https://prove2.me/theorems/174675ea-9880-5e87-9c8c-e7bf0f7da8f6
-- title:
--   Multiplicity One Rational Rows Sized Statement
-- statement:
--   Definitions and structural lemmas for Multiplicity One Rational Rows Sized Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityOneRationalRowsSizedStatement.lean

import Mathlib
import Definitions.hex_1a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneRationalRowsSized
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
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


