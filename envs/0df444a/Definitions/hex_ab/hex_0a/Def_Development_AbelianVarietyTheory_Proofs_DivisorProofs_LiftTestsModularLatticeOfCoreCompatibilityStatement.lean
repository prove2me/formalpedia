-- Prove2me | Definitions.hex_ab.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibilityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibilityStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T05:56:36.426617+00:00
-- url     : https://prove2.me/theorems/ab0a6281-9c21-595a-9745-c553fb42a8df
-- title:
--   Lift Tests Modular Lattice Of Core Compatibility Statement
-- statement:
--   Definitions and structural lemmas for Lift Tests Modular Lattice Of Core Compatibility Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftTestsModularLatticeOfCoreCompatibilityStatement.lean

import Mathlib
import Definitions.hex_bd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibility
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


