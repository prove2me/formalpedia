-- Prove2me | solution 1 for GlobalTheory.FrameGen.det_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:03.898836+00:00
-- url     : https://prove2.me/submissions/0560a6b2-3c5d-4e8b-819f-9d17ea9577a6

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_FrameGen_gs_top
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_34.hex_86.Thm_GlobalTheory_FrameGen_hom_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
namespace GlobalTheory.FrameGen
theorem _root_.solution (hL : L.IsLB) {U U' : Z.Opens} {Y V : Scheme.{0}} {x : Y ⟶ Z} {v : V ⟶ Z} {n : ℕ}
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))} {b' : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk U'.ι))}
    {f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))} (hf : BasisAlong G L N (𝟙 _) f)
    {h : Over.mk v ⟶ Over.mk U.ι} {h' : Over.mk v ⟶ Over.mk U'.ι} {P : Matrix (Fin n) (Fin n) Γ(V, ⊤)}
    (hP : Rel G L N h b h' b' P) (c : Γ(V, ⊤)ˣ) (hc : c.val = P.det) (y : Y ⟶ V) (e : y ≫ v = x)
    {xU : Over.mk x ⟶ Over.mk U.ι} {xU' : Over.mk x ⟶ Over.mk U'.ι} {M M' : GL (Fin n) Γ(Y, ⊤)}
    (hM : Rel G L N xU b (𝟙 _) f M.val) (hM' : Rel G L N xU' b' (𝟙 _) f M'.val) {Y' : Scheme.{0}} (r : Y' ⟶ Y) (z : Y') :
    gm r z ⊤ (Matrix.GeneralLinearGroup.det M) = gm (r ≫ y) z ⊤ c * gm r z ⊤ (Matrix.GeneralLinearGroup.det M') := by
  have r₁ := hP.pull (Over.homMk y e : Over.mk x ⟶ Over.mk v)
  rw [hom_unique (_ ≫ h) xU, hom_unique (_ ≫ h') xU'] at r₁
  have e₁ : M.val = P.map y.appTop.hom * M'.val := hM.unique hL hf (r₁.trans hM')
  have e₂ : M.val.det = y.appTop.hom c.val * M'.val.det := by
    rw [e₁, hc, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
  apply Units.ext
  rw [Units.val_mul, ← gs_unit _ z ⊤ trivial, ← gs_unit _ z ⊤ trivial, ← gs_unit _ z ⊤ trivial, gs_top, gs_top, gs_top,
    ← gT_comp, ← map_mul]
  exact congrArg (gT r z) e₂
end GlobalTheory.FrameGen
