-- Prove2me | solution 1 for GroundTheory.Global.comap_isogBaseChange_bcEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:06.784844+00:00
-- url     : https://prove2.me/submissions/ab8c0625-6501-46e3-8326-b0a9e689e3f8

import Mathlib
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Definitions.hex_89.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentField
import Theorems.hex_3f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genX
import Theorems.hex_54.hex_06.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genY
import Theorems.hex_2c.hex_61.Thm_GroundTheory_Arith_Abelian_algHom_ext_gen
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_1a.hex_0b.Thm_GroundTheory_Global_isogBaseChange_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff CoordinateRing)
open scoped Polynomial.Bivariate
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
  {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') (g : E'.toAffine.FunctionField) :
    (isogBaseChange (F' := Ω) φ).comap (bcEmb (F' := Ω) E' g) = bcEmb (F' := Ω) E (φ.comap g) := by
  obtain ⟨⟨x, y, h, he, -⟩, -⟩ := φ.2
  have hx : (isogBaseChange (F' := Ω) φ).x = bcEmb (F' := Ω) E φ.x := by
    simp only [Isogeny.x, GroundTheory.Global.isogBaseChange, GroundTheory.Global.bcPoint, he]
    rfl
  have hy : (isogBaseChange (F' := Ω) φ).y = bcEmb (F' := Ω) E φ.y := by
    simp only [Isogeny.y, GroundTheory.Global.isogBaseChange, GroundTheory.Global.bcPoint, he]
    rfl
  have : ((isogBaseChange (F' := Ω) φ).comap.restrictScalars F).comp (bcEmb (F' := Ω) E') =
      (bcEmb (F' := Ω) E).comp φ.comap := by
    apply algHom_ext_gen E'
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, bcEmb_genX, Isogeny.comap_genX, hx]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, bcEmb_genY, Isogeny.comap_genY, hy]
  exact DFunLike.congr_fun this g
end GroundTheory.Global
