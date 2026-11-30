-- Prove2me | Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:35:19.114518+00:00
-- url     : https://prove2.me/theorems/07fb90ea-7d75-43b2-a3b8-2d1e32214a4d
-- title:
--   Lb Iso Cube LBMul Right Of
-- statement:
--   Definitions and structural lemmas for Lb Iso Cube LBMul Right Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoCubeLBMulRightOf.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.LamCalc
open GlobalTheory.PrimNorm
section Tensor
variable {X X' Y : Scheme.{0}}
end Tensor
section Cube
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
  {L : LB A.left} {M : LB B.left} {T : Over S}
def cubeProd (L : LB A.left) (x y x' y' : T ⟶ A) : LB T.left :=
  LB.LinComb L (K := ULift.{0} (Finset (Fin 2)) ⊕ ULift.{0} (Finset (Fin 2)))
    (Sum.elim (fun I => (psum A ![x, y] I.down).left) (fun I => (psum A ![x', y'] I.down).left))
    (Sum.elim (fun I => (-1) ^ (2 - I.down.card)) (fun I => (-1) ^ (2 - I.down.card)))
variable {X Y : Over S} {f₁ : X ⟶ A} {f₂ : Y ⟶ A} {g₁ : X ⟶ B} {g₂ : Y ⟶ B}
end Cube
end GlobalTheory.LamCalc


