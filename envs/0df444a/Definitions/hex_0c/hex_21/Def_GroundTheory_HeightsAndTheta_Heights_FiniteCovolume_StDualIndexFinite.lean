-- Prove2me | Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:10.803002+00:00
-- url     : https://prove2.me/theorems/0c211cb2-9c44-56c2-90d6-f616ee422452
-- title:
--   St Dual Index Finite
-- statement:
--   Definitions and structural lemmas for St Dual Index Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/StDualIndexFinite.lean

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W]
def DualIndexFinite.Statement (h : HermitianForm F E W) : Prop :=
  ∀ La : AddSubgroup W, IsLattice E La → IsIntegralOn h La → La.relIndex (dualLattice h La) ≠ 0
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


