-- Prove2me | Definitions.hex_9b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerPreservesSchwartzSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerPreservesSchwartzSpaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:59.483412+00:00
-- url     : https://prove2.me/theorems/9b61d337-c0f9-5318-8900-282ab3403200
-- title:
--   Eigen Intertwiner Preserves Schwartz Space Statement
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Preserves Schwartz Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerPreservesSchwartzSpaceStatement.lean

import Mathlib
import Definitions.hex_7e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerPreservesSchwartzSpace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix


