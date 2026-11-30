-- Prove2me | solution 1 for GlobalTheory.LBFrameEx.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:30:10.573453+00:00
-- url     : https://prove2.me/submissions/d4c1dbee-4b70-47ce-95c4-c9f21bfd4339

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_db.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasis
import Theorems.hex_3e.hex_55.Thm_GlobalTheory_LBFrameEx_isBas
import Theorems.hex_8b.hex_07.Thm_GlobalTheory_LBFrameEx_isFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBFrameEx
variable {X : Scheme.{0}}
namespace GlobalTheory.LBFrameEx
theorem _root_.solution : ∀ (X : Scheme.{0}) (L : LB X), L.IsLB → ∃ (C : Type) (_ : Category.{0} C) (_ : Quiver.IsThin C)
    (G : C ⥤ AffOp X) (u : ∀ (T T' : C) (_ : T ⟶ T'), Γ(X, opOf G T')ˣ),
    IsBas (opOf G) ∧ IsFrame L (opOf G) (opOf_le G) u :=
  fun X L hL => ⟨Ch L, inferInstance, fun _ _ => inferInstance, opF L, unit L, isBas L hL, isFrame L hL⟩
end GlobalTheory.LBFrameEx
