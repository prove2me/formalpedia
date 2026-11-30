-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.cartanType_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:58.318812+00:00
-- url     : https://prove2.me/submissions/d60000d1-37ee-4677-ad58-ff9f8cbf4179

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_72.hex_73.Thm_GroundTheory_Automorphic_Spherical_cartanType_eq
import Theorems.hex_99.hex_26.Thm_GroundTheory_Automorphic_Spherical_cartanType_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (g : GL (Fin n) F) {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    cartanType F n (g * k) = cartanType F n g := by
  refine cartanType_eq (cartanType_spec g).1 ?_
  obtain ⟨k₁, hk₁, k₂, hk₂, hg⟩ := (Cartan.mem_doubleCoset_diagPow F n).1 (cartanType_spec g).2
  refine (Cartan.mem_doubleCoset_diagPow F n).2 ⟨k₁, hk₁, k₂ * k, mul_mem hk₂ hk, ?_⟩
  conv_lhs => rw [hg]
  group
end GroundTheory.Automorphic.Spherical
