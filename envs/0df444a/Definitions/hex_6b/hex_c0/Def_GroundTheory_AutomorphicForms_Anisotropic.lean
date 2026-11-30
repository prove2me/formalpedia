-- Prove2me | Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
-- name    : GroundTheory_AutomorphicForms_Anisotropic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:25:43.639312+00:00
-- url     : https://prove2.me/theorems/6bc0bd73-9edd-521f-9907-66b73cd696e7
-- title:
--   Anisotropic
-- statement:
--   Definitions and structural lemmas for Anisotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Anisotropic.lean

import Mathlib
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
noncomputable section
namespace Anisotropic
section Unitary
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module E V] (h : HermitianForm K E V) (v : Basis ι E V)
end Unitary
section Division
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D]
attribute [local instance] adeleTensorTopology isModuleTopology_adeleTensor
  isTopologicalRing_adeleTensor t2Space_adeleTensor
variable {K D} {d : ℕ} (b : Basis (Fin d) K D)
end Division
end Anisotropic
end
end GroundTheory.Automorphic


