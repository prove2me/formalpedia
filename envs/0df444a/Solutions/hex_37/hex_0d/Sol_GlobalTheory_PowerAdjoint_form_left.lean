-- Prove2me | solution 1 for GlobalTheory.PowerAdjoint.form_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:00:13.217999+00:00
-- url     : https://prove2.me/submissions/6bc1a3ce-8e18-4b51-82a4-157780f7f5a7

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegPreBundleMulLeft
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PowerAdjoint
open GlobalTheory.CechPic
variable {M : Type} {V : Type 1} [AddCommGroup M] [AddCommGroup V] {n : Type} [Fintype n]
namespace GlobalTheory.PowerAdjoint
theorem _root_.solution (B : M →+ M →+ V) (W m : Matrix n n ℤ) (x y : n → M) :
    form B W (fun u => ∑ v, m u v • x v) y = form B (m.transpose * W) x y := by
  have hL : form B W (fun u => ∑ v, m u v • x v) y = ∑ u, ∑ v, ∑ w, (W u v * m u w) • B (x w) (y v) := by
    simp [form, Finset.smul_sum, smul_smul, map_sum]
  have hR : form B (m.transpose * W) x y = ∑ w, ∑ v, ∑ u, (m u w * W u v) • B (x w) (y v) := by
    simp [form, Matrix.mul_apply, Finset.sum_smul]
  rw [hL, hR]
  calc ∑ u, ∑ v, ∑ w, (W u v * m u w) • B (x w) (y v)
      = ∑ u, ∑ w, ∑ v, (W u v * m u w) • B (x w) (y v) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w, ∑ u, ∑ v, (W u v * m u w) • B (x w) (y v) := Finset.sum_comm
    _ = ∑ w, ∑ v, ∑ u, (m u w * W u v) • B (x w) (y v) := Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end GlobalTheory.PowerAdjoint
