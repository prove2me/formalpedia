-- Prove2me | solution 1 for GlobalTheory.UPoinc.LocSpread.exists_affine_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:11:23.831478+00:00
-- url     : https://prove2.me/submissions/06b8c773-16ed-4664-b946-f6a698f2d4e4

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_d1.hex_95.Thm_GlobalTheory_UPoinc_LocSpread_exists_affine_subset
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_ZH_RatModel_ringOn_anti
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}
namespace GlobalTheory.UPoinc.LocSpread
theorem _root_.solution {V : M.Z.Opens} (hwV : w ∈ V) (h : ratHull (M.ringOn V) ≤ M.O w) {a : ratHull (M.ringOn V)}
    (ha : IsUnit ((Subalgebra.inclusion h).toRingHom a)) :
    ∃ (U : M.Z.Opens) (hle : U ≤ V), IsAffineOpen U ∧ w ∈ U ∧
      IsUnit ((Subalgebra.inclusion (ratHull_mono (RatModel.ringOn_anti (M := M) hle))).toRingHom a) := by
  obtain ⟨h0, h1⟩ := (RatModel.isUnit_O_iff _).1 ha
  obtain ⟨U, hle, hU, hw, hs⟩ := exists_affine_subset hwV (Set.finite_singleton _) (Set.singleton_subset_iff.2 h1)
  exact ⟨U, hle, hU, hw, IsUnit.of_mul_eq_one ⟨_, le_ratHull _ (hs rfl)⟩ (Subtype.ext (mul_inv_cancel₀ h0))⟩
end GlobalTheory.UPoinc.LocSpread
