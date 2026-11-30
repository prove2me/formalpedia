-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.normMulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:00.485777+00:00
-- url     : https://prove2.me/submissions/4a42a402-e1a0-4611-80bf-6818cd0313f4

import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_00.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_norm
import Theorems.hex_42.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_pow__423ee7
import Theorems.hex_bf.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_of_mul
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} (Xo : Moduli D l)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (N : ℕ) : ∃ α₀ : LB.Gen (LB.LinComb Xo.univ.t.PP.L (K := Fin 2)
    ![𝟙 Xo.univ.t.G.left, (mulA Xo.univ.t.G N).left] ![(N : ℤ) ^ 2, -1]), α₀.IsGen ∧
      IsNormMul Xo.univ.t.G Xo.univ.t.PP.L Xo.univ.t.PP.rig N α₀ := by
  have : IsMonHom (mulA Xo.univ.t.G N) := isMonHom_of_mul _ fun _ x y => by
    simp only [mulA, MonObj.comp_pow, Category.comp_id, mul_pow]
  obtain ⟨α, hα, v⟩ := exists_norm (L := Xo.univ.t.PP) (mulA Xo.univ.t.G N) (a := N ^ 2) (b := 1) (a' := (N : ℤ) ^ 2) (b' := 1)
    (by push_cast; rfl) rfl ((genOf_pow Xo.univ.t.cub Xo.univ.t.sym (𝟙 _) N).congr fun _ _ h => by rw [pow_one]; rfl)
  exact ⟨α, hα, corr_of_val Xo.univ.t.PP.isLB fun y I hI => ((val_pull hI _ _ _).trans (v y I hI)).trans
    (((val_mul hI _ _ _).trans (congrArg₂ (· * ·) (map_zpow _ _ _) (val_inv _ _))).trans (by rw [zpow_sub, zpow_one]; rfl)).symm⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
