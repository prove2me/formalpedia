-- Prove2me | solution 1 for CrystallinePoints.Pd.isPerfPair_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:13:36.553376+00:00
-- url     : https://prove2.me/submissions/ffce58f8-4f1e-4d72-87db-39fa0208a810

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4d.hex_6c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_IsPerfPairOfSurjective
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_31.hex_2b.Thm_GlobalTheory_SymmetricSemicharacter_neg_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
namespace CrystallinePoints.Pd
theorem _root_.solution {R : Type} {G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    [Module.IsReflexive R G] (ψ : LinearMap.BilinForm R G) (ha : ψ.IsAlt) (hs : Function.Surjective ψ) :
    LinearMap.IsPerfPair ψ := by
  have hi : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    refine (Module.bijective_dual_eval R G).1 (LinearMap.ext fun χ ↦ ?_)
    obtain ⟨y, rfl⟩ := hs χ
    rw [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply, ← ha.neg_eq, hx, LinearMap.zero_apply, neg_zero]
  have hf : ∀ x, LinearMap.flip ψ x = ψ (-x) := fun x ↦ LinearMap.ext fun y ↦ by
    rw [LinearMap.flip_apply, map_neg, LinearMap.neg_apply, ha.neg_eq]
  refine ⟨⟨hi, hs⟩, fun x y h ↦ neg_injective (hi (by rw [← hf, ← hf, h])), fun χ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hs χ
  exact ⟨-y, by rw [hf, neg_neg]⟩
end CrystallinePoints.Pd
