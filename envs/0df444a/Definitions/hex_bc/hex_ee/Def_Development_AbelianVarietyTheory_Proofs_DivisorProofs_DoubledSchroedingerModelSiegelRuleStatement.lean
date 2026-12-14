-- Prove2me | Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSchroedingerModelSiegelRuleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSchroedingerModelSiegelRuleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:38:50.549033+00:00
-- url     : https://prove2.me/theorems/bcee1250-1eb9-5d96-ba24-793e976c6a0d
-- title:
--   Doubled Schroedinger Model Siegel Rule Statement
-- statement:
--   Definitions and structural lemmas for Doubled Schroedinger Model Siegel Rule Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSchroedingerModelSiegelRuleStatement.lean

import Mathlib
import Definitions.hex_e8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSchroedingerModelSiegelRule
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


