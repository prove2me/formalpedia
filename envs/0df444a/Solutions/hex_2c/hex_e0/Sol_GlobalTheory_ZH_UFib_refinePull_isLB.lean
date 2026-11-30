-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.refinePull_isLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:09.621131+00:00
-- url     : https://prove2.me/submissions/f3b6d0d6-a612-4881-be1c-4bbed16739b0

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_96.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtCharts
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_ZH_UFib_gm_refinePull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib
namespace GlobalTheory.ZH.UFib
theorem _root_.solution {X Y : Scheme.{0}} (A : LB Y) (hA : A.IsLB) (π : X ⟶ Y) {I : Type} (V : I → X.Opens)
    (idx : I → A.ι) (le : ∀ l, V l ≤ π ⁻¹ᵁ A.U (idx l)) (hV : ⨆ l, V l = ⊤) : (refinePull A π V idx le).IsLB := by
  refine ⟨hV, fun (l : I) => unit_ext (V := V l) fun y hy => ?_,
    fun (i j k : I) => unit_ext (V := V i ⊓ V j ⊓ V k) fun y hy => ?_⟩
  · refine (gm_res (𝟙 X) y _ hy _).trans ((gm_refinePull A π V idx le y l l hy hy).trans ?_)
    exact (mul_eq_left.1 (gm_cocycle hA π y (le l hy) (le l hy) (le l hy))).trans (map_one _).symm
  · refine (map_mul _ _ _).trans ((congrArg₂ (· * ·)
      ((gm_res (𝟙 X) y _ hy _).trans (gm_refinePull A π V idx le y i j hy.1.1 hy.1.2))
      ((gm_res (𝟙 X) y _ hy _).trans (gm_refinePull A π V idx le y j k hy.1.2 hy.2))).trans
      ((gm_cocycle hA π y (le i hy.1.1) (le j hy.1.2) (le k hy.2)).trans
      ((gm_res (𝟙 X) y _ hy _).trans (gm_refinePull A π V idx le y i k hy.1.1 hy.2)).symm))
end GlobalTheory.ZH.UFib
