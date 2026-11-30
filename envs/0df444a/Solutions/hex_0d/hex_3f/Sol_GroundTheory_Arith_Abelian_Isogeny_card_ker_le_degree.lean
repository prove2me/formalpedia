-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.card_ker_le_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:00:20.021888+00:00
-- url     : https://prove2.me/submissions/e55d059b-e52c-4679-a1fb-dc197e655290

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : Nat.card φ.pointHom.ker ≤ φ.degree := by
  have := φ.finiteDimensional
  have hc := Nat.card_le_card_of_injective _ φ.kerTranslate_injective
  rw [Nat.card_eq_fintype_card (α := E.toAffine.FunctionField →ₐ[φ.comap.fieldRange] _)] at hc
  exact hc.trans AlgHom.card_le
end GroundTheory.Arith.Abelian.Isogeny
