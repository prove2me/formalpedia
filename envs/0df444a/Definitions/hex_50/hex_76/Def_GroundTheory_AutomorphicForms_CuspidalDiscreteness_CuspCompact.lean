-- Prove2me | Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:30:13.207909+00:00
-- url     : https://prove2.me/theorems/50768c6c-ebb2-5c40-ae68-40a7c605be80
-- title:
--   Cusp Compact
-- statement:
--   Definitions and structural lemmas for Cusp Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspCompact.lean

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Theorems.hex_9d.hex_c4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isClosed_cuspidalL2
import Theorems.hex_9a.hex_50.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isInvariant_cuspidalL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
instance completeSpace_cuspidalL2 : CompleteSpace (cuspidalL2 μ) :=
  (isClosed_cuspidalL2 μ).completeSpace_coe
def cuspRep : UnitaryRep (normOneGL K n) (cuspidalL2 μ) :=
  (rightRegularRep Γ₁ μ).restrict (cuspidalL2 μ) (isInvariant_cuspidalL2 μ)
end CuspidalSpectrum
end
end GroundTheory.Automorphic


