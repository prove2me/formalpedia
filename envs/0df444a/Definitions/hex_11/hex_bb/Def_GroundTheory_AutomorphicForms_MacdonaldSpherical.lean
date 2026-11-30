-- Prove2me | Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
-- name    : GroundTheory_AutomorphicForms_MacdonaldSpherical
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:32:50.877017+00:00
-- url     : https://prove2.me/theorems/11bbaff0-85d7-5b75-9588-dc5022b08428
-- title:
--   Macdonald Spherical
-- statement:
--   Definitions and structural lemmas for Macdonald Spherical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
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
namespace Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
noncomputable local instance fintypeResidue' : Fintype 𝓀[F] := Fintype.ofFinite _
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
variable (μ) in

def zonalSpherical (z : Fin n → ℂˣ) (g : GL (Fin n) F) : ℂ :=
  (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹ *
    ∫ x, (integralGL F n : Set (GL (Fin n) F)).indicator (fun _ => (1 : ℂ)) x *
      sphericalFun (paramChar F z) (x * g) ∂μ
end Spherical
end GroundTheory.Automorphic


