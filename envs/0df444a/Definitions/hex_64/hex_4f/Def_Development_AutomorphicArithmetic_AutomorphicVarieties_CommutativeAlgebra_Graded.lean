-- Prove2me | Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:56:36.381111+00:00
-- url     : https://prove2.me/theorems/644f70d8-a13e-5041-b3cc-e01ebe04dcd0
-- title:
--   Graded
-- statement:
--   Definitions and structural lemmas for Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/Graded.lean

import Definitions.hex_76.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrInternal
import Theorems.hex_90.hex_ab.Thm_UpperTheory_V_Alg_gr_internal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Alg.WPres
variable {O X R : Type} [CommRing O] [AddCommGroup X] [DecidableEq X] [CommRing R] [Algebra O R] (W : WPres O X R)
instance gradedAlgebra : GradedAlgebra W.gr :=
  { (inferInstance : SetLike.GradedMonoid W.gr), (UpperTheory.V.Alg.gr_internal O X R W).chooseDecomposition with }
def originA (h : W.HasOrigin) : W.A →ₐ[O] O := (W.origin h).comp W.A.val
omit [DecidableEq X] in

def quot {R' : Type} [CommRing R'] [Algebra O R'] (p : R →ₐ[O] R') (hp : Function.Surjective p)
    (h : IsHomog O W.wt (RingHom.ker (p.comp W.π))) : WPres O X R' where
  σ := W.σ
  wt := W.wt
  π := p.comp W.π
  surj := hp.comp W.surj
  homog := h
end UpperTheory.V.Alg.WPres


