-- Prove2me | Definitions.hex_84.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSubstitutionColumnStepRenameConjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSubstitutionColumnStepRenameConjStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T06:29:04.082101+00:00
-- url     : https://prove2.me/theorems/84674e3b-c2a5-59ba-9bd2-e0a79eea8765
-- title:
--   Fock Substitution Column Step Rename Conj Statement
-- statement:
--   Definitions and structural lemmas for Fock Substitution Column Step Rename Conj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSubstitutionColumnStepRenameConjStatement.lean

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSubstitutionColumnStepRenameConj
import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar


