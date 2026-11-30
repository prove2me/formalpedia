-- Prove2me | solution 1 for GlobalTheory.FrameGen.TraitBasis.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:48:38.046057+00:00
-- url     : https://prove2.me/submissions/e64bef2b-4c9c-40f3-bd64-10f63555829c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_00.hex_e5.Thm_GlobalTheory_FrameGen_cDvr_powerSeries
import Theorems.hex_24.hex_73.Thm_GlobalTheory_FrameGen_appTop_injective
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique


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
variable {U : Z.Opens} {m n : ℕ} {b : Fin m → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))}
namespace GlobalTheory.FrameGen
namespace TraitBasis
theorem _root_.solution (hL : L.IsLB) (hb : TraitBasis G L N U b) {F : Type} [Field F] [CharZero F] {w : Sp F ⟶ Z}
    (hw : Set.range w ⊆ abLocus G) {y : Over.mk w ⟶ Over.mk U.ι} {T₁ : Over Z} {h₁ : Over.mk w ⟶ T₁}
    {a : Fin n → LB.Sec (LPow G L (N : ℤ) T₁)} {M M'} (H : Rel G L N h₁ a y b M) (H' : Rel G L N h₁ a y b M') :
    M = M' := by
  let g : Over.mk (spMap (PowerSeries.C (R := F)) ≫ w) ⟶ Over.mk w := Over.homMk (spMap (PowerSeries.C (R := F))) rfl
  have hB := hb.basis (cDvr_powerSeries F) (g ≫ y) (by rintro _ ⟨t, rfl⟩; exact hw ⟨_, rfl⟩)
  have e := (H.pull g).unique hL hB (H'.pull g)
  ext1 k i
  exact appTop_injective _ (PowerSeries.C_injective (R := F)) (congrFun (congrFun e k) i)
end TraitBasis
end GlobalTheory.FrameGen
