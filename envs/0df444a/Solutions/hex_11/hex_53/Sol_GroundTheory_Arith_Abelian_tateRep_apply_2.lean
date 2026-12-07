-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.tateRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:42:13.597494+00:00
-- url     : https://prove2.me/submissions/333d9f3d-0a0c-4354-86c9-803e6a4b3630

import Mathlib
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_c1.hex_2d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open AddSubgroup
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {A : Type*} [AddCommGroup A]
theorem solution {G : Type*} [Monoid G] (φ : G →* AddMonoid.End A) (g : G)
    (t : TateModule ℓ A) (k : ℕ) :
    ((tateRep φ g t : TateModule ℓ A) : ℕ → A) k = φ g ((t : ℕ → A) k) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
