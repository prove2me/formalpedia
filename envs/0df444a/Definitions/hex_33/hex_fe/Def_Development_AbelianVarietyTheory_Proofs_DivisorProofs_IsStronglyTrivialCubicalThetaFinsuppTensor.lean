-- Prove2me | Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialCubicalThetaFinsuppTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialCubicalThetaFinsuppTensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:17:57.097839+00:00
-- url     : https://prove2.me/theorems/33fef24f-6d5e-5953-ab81-037d0abb8a88
-- title:
--   Is Strongly Trivial Cubical Theta Finsupp Tensor
-- statement:
--   Definitions and structural lemmas for Is Strongly Trivial Cubical Theta Finsupp Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStronglyTrivialCubicalThetaFinsuppTensor.lean

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.TensBal
section Alg
variable {r : ℕ} {U : Type} [CommGroup U]
end Alg
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
def cPHom (D : DegPre R) (T : Over (Spec (CommRingCat.of R))) : Multiplicative D.X →* (T ⟶ D.P.A) :=
  MonoidHom.mk' (fun x => DVR.cP D T x.toAdd) fun a b => DVR.cPoint_add D T a.toAdd b.toAdd
end GlobalTheory.TensBal


