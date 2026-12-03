-- Prove2me | Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- name    : GroundTheory_AutomorphicForms_GL2_GJUnramified
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:56:47.304651+00:00
-- url     : https://prove2.me/theorems/c661a32d-2d75-5567-910b-3cfc37867a13
-- title:
--   GJUnramified
-- statement:
--   Definitions and structural lemmas for GJUnramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (F n) in

def integralMatrixSet : Set (Matrix (Fin n) (Fin n) F) :=
  Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => (𝒪[F] : Set F)
variable (F n) in

def integralIndicator : Matrix (Fin n) (Fin n) F → ℂ :=
  (integralMatrixSet F n).indicator 1
section ZetaNonvanishing₂
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
end ZetaNonvanishing₂
end GodementJacquet
end GroundTheory.Automorphic


