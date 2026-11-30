-- Prove2me | solution 1 for GlobalTheory.GoodPoint.isUnit_powVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:06:29.444847+00:00
-- url     : https://prove2.me/submissions/ada7d5eb-a58c-4486-821e-77397103078a

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_44.hex_79.Thm_GlobalTheory_GoodPoint_ptSecT_snd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {Z : Scheme.{0}}
namespace GlobalTheory.GoodPoint
theorem _root_.solution {k : ℤ} {s : LB.Sec (LPow A L k T)} {x : T ⟶ A}
    {τ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => x.left) (fun _ => k))} {v : Γ(T.left, ⊤)}
    (h : IsValueAt A L k s x τ v) (hv : IsUnit v) {z : T.left} {J : (T.left ⟶ A.left) → L.ι} (hJ : Good L z J) :
    IsUnit (powVal s (ptSecT A x).left z J) := by
  let j : Fin 1 → L.ι := fun _ => J ((ptSecT A x).left ≫ (snd T A).left)
  have e : (ptSecT A x).left ≫ (snd T A).left = x.left := by rw [← Over.comp_left, ptSecT_snd]
  have hm : (𝟙 T.left : T.left ⟶ T.left) z ∈ LB.wchart L (fun _ : Fin 1 => x.left) j :=
    Set.mem_iInter.2 fun _ => by
      have := hJ ((ptSecT A x).left ≫ (snd T A).left)
      rw [show ((ptSecT A x).left ≫ (snd T A).left) z = x.left z by rw [e]] at this
      exact this
  have le := val_le A L x j
  have e₁ := ((gs_res (𝟙 T.left) z le hm _).trans (gs_pull (𝟙 T.left) _ z _ (le hm) _)).symm.trans
    ((congrArg (gs (𝟙 T.left) z _) (h j)).trans ((gs_mul (𝟙 T.left) z _ hm _ _).trans
      (congrArg₂ (· * ·) (gs_res (𝟙 T.left) z le_top hm _) (gs_unit (𝟙 T.left) z _ hm _))))
  rw [Category.id_comp] at e₁
  obtain ⟨v, rfl⟩ := hv
  rw [gs_unit _ z ⊤ trivial] at e₁
  exact (congrArg IsUnit e₁).mpr ((Units.isUnit _).mul (Units.isUnit _))
end GlobalTheory.GoodPoint
