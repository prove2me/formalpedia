-- Prove2me | Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:55.888551+00:00
-- url     : https://prove2.me/theorems/c12a6ea0-3b3c-5f5f-9e27-ff3e099c0d6d
-- title:
--   Val RConst Hom
-- statement:
--   Definitions and structural lemmas for Val RConst Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
theorem pow_chart_le (L : LB X) (N : ℕ) (g : Y ⟶ X) (j : Fin 1 → L.ι) :
    (LB.LinComb L (K := Fin 1) (fun _ => g) (fun _ => (N : ℤ))).U j ≤ g ⁻¹ᵁ (lbPow L N).U (fun _ => j 0) := by
  intro y hy
  have h0 := (mem_wchart (φ := fun _ : Fin 1 => g)).1 hy 0
  exact (mem_wchart (φ := fun _ : PUnit => 𝟙 X)).2 fun _ => h0
def pullPow {L : LB X} {N : ℕ} (g : Y ⟶ X) (t : (lbPow L N).Sec) :
    (LB.LinComb L (K := Fin 1) (fun _ => g) (fun _ => (N : ℤ))).Sec where
  f j := (g.appLE _ _ (pow_chart_le L N g j)).hom (t.f (fun _ => j 0))
  compat j j' := fn_ext fun y hy => by
    have h₁ := pow_chart_le L N g j hy.1
    have h₂ := pow_chart_le L N g j' hy.2
    have e := sec_trans t g y h₁ h₂
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_appLE g _ _ _ (𝟙 Y) y hy.1,
      gs_appLE g _ _ _ (𝟙 Y) y hy.2, Category.id_comp, gs_unit _ y _ hy]
    refine e.trans (congrArg₂ (· * ·) (congrArg Units.val ?_) rfl)
    refine Eq.trans ?_ (gm_linComb L (K := Fin 1) (fun _ => g) (fun _ => (N : ℤ)) (𝟙 Y) y j j' hy.1 hy.2).symm
    simp only [Geo.Tor.trF, Fintype.prod_unique, Category.comp_id, Category.id_comp]
    rfl
end GlobalTheory.ZH.CrdMove


