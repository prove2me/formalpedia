-- Prove2me | Definitions.hex_22.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowIdelicRestrictionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowIdelicRestrictionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:21:34.540997+00:00
-- url     : https://prove2.me/theorems/224890fc-d0de-58ab-bde0-9914faeb1665
-- title:
--   Restricts To Quadratic Sign Pow Idelic Restriction Statement
-- statement:
--   Definitions and structural lemmas for Restricts To Quadratic Sign Pow Idelic Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictsToQuadraticSignPowIdelicRestrictionStatement.lean

import Mathlib
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowIdelicRestriction
import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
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


