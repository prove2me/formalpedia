-- Prove2me | Definitions.hex_2c.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCocompact
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCocompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T04:55:49.555938+00:00
-- url     : https://prove2.me/theorems/2cb0a8b0-0ca7-4fad-8bb5-c947fc12d0ee
-- title:
--   PUnipotent Cocompact
-- statement:
--   Definitions and structural lemmas for PUnipotent Cocompact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PUnipotentCocompact.lean

import Mathlib
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentHorizontal
import Definitions.hex_74.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentCentral
import Definitions.hex_49.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWittPartner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


