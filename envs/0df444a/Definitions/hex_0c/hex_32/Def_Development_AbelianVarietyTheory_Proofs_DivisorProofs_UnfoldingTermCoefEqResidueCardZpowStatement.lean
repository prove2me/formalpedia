-- Prove2me | Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpowStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:19:35.423485+00:00
-- url     : https://prove2.me/theorems/0c329ec1-d927-582d-929d-448d64cc6a99
-- title:
--   Unfolding Term Coef Eq Residue Card Zpow Statement
-- statement:
--   Definitions and structural lemmas for Unfolding Term Coef Eq Residue Card Zpow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingTermCoefEqResidueCardZpowStatement.lean

import Mathlib
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw


