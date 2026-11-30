-- Prove2me | Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
-- name    : GroundTheory_AutomorphicForms_Spherical
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:10:09.602296+00:00
-- url     : https://prove2.me/theorems/6922b07f-7c91-5f60-bdb2-283636638e6c
-- title:
--   Spherical
-- statement:
--   Definitions and structural lemmas for Spherical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Spherical.lean

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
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
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra HeckeAlgebraLevel
namespace Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
section Characters
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Characters
end Spherical
end GroundTheory.Automorphic


