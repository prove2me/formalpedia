-- Prove2me | solution 1 for GlobalTheory.FrameGen.const_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:50:03.992598+00:00
-- url     : https://prove2.me/submissions/ce64df3a-565e-4d47-9f98-65d231697a2a

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_00.hex_e5.Thm_GlobalTheory_FrameGen_cDvr_powerSeries
import Theorems.hex_94.hex_79.Thm_GlobalTheory_FrameGen_nontrivial_top
import Theorems.hex_93.hex_87.Thm_GlobalTheory_FrameGen_trait_matrix
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
variable {R : Type} [CommRing R] [IsDomain R] {x : Sp (FractionRing R) ⟶ Z}
  {f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))}
namespace GlobalTheory.FrameGen
theorem _root_.solution [CharZero R] (hL : L.IsLB) (hb : TraitBasis G L N U b) (hx : Set.range x ⊆ abLocus G)
    (hf : IsFrame G L N x f) {xU : Over.mk x ⟶ Over.mk U.ι} {M} (hM : Rel G L N xU b (𝟙 _) f M) :
    ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Nontrivial A) (_ : Nontrivial B) (p : Γ(Sp (FractionRing R), ⊤) →+* B)
      (q : A →+* B) (M' : Matrix (Fin m) (Fin n) A) (P' : Matrix (Fin n) (Fin m) A), M' * P' = 1 ∧ P' * M' = 1 ∧
      Matrix.map M p = M'.map q := by
  let K := FractionRing R
  let W := PowerSeries K
  obtain ⟨M', P', H⟩ := trait_matrix hL hb hx hf hM (cDvr_powerSeries K) ((PowerSeries.C (R := K)).comp (algebraMap R K))
    ((algebraMap W (FractionRing W)).comp (PowerSeries.C (R := K))) (fun _ => rfl)
    (χ := spMap (PowerSeries.C (R := K)) ≫ x) (by rw [spMap_comp, Category.assoc])
    ((Over.homMk (spMap (PowerSeries.C (R := K))) rfl : Over.mk (spMap (PowerSeries.C (R := K)) ≫ x) ⟶ Over.mk x) ≫ xU)
  exact ⟨_, _, inferInstance, inferInstance, nontrivial_top W, nontrivial_top (FractionRing W), _, _, M', P', H⟩
end GlobalTheory.FrameGen
