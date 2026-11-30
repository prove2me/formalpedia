-- Prove2me | Definitions.hex_f8.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KillLoc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KillLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:17:46.325941+00:00
-- url     : https://prove2.me/theorems/f87b51cb-cd42-51f7-91cc-1238535155a0
-- title:
--   Kill Loc
-- statement:
--   Definitions and structural lemmas for Kill Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/KillLoc.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_f8.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSmall
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.Alg.KillLoc
open Matrix
section MC
variable {Γ R ι : Type} [TopologicalSpace Γ] [CommRing R] [Fintype ι] [DecidableEq ι] {I : Ideal R}
def MC (I : Ideal R) (f : Γ → Matrix ι ι R) : Prop :=
  ∀ n : ℕ, IsLocallyConstant fun g => (Ideal.Quotient.mk (I ^ n)).mapMatrix (f g)
end MC
section Mask
variable {O : Type} [CommRing O] {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] {w : ι → X}
  {k : Type} [CommRing k] [Algebra O k]
open Classical in
noncomputable def mask (w : ι → X) (j : X) : Matrix ι ι k →+ Matrix ι ι k where
  toFun Y := Matrix.of fun a b => if w a - w b = j then Y a b else 0
  map_zero' := by ext a b; simp
  map_add' Y Z := by ext a b; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp
end Mask
section Small
variable {O : Type} [CommRing O] [IsLocalRing O] {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] {w : ι → X}
  (Φ : FormData O w) {R : Type} [CommRing R] [Algebra O R] [IsCO O R] {R' : Type} [CommRing R'] [Algebra O R']
  [IsCO O R'] (p : R →ₐ[O] R')
end Small
end UpperTheory.V.Alg.KillLoc


