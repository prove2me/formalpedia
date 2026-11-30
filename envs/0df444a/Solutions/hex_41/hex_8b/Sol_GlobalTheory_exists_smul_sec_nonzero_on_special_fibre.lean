-- Prove2me | solution 1 for GlobalTheory.exists_smul_sec_nonzero_on_special_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:02:35.131166+00:00
-- url     : https://prove2.me/submissions/f3e645f9-4184-4189-9bdc-81c8b2f8ffe3

import Mathlib
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingExistsAssociatedOfSumEqZero
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_PrimSec_app_rs
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_PrimSec_app_cst
import Theorems.hex_55.hex_da.Thm_GlobalTheory_PrimSec_mem_basicOpen_rs
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_PrimSec_app_injective
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_b1.hex_f4.Thm_GlobalTheory_PrimSec_rs_loc
import Theorems.hex_f3.hex_20.Thm_GlobalTheory_PrimSec_loc_trans
import Theorems.hex_d7.hex_36.Thm_GlobalTheory_PrimSec_exists_of_ne
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_PrimSec_exists_of_eq
import Theorems.hex_84.hex_fb.Thm_GlobalTheory_PrimSec_exists_eq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory.PrimSec
namespace GlobalTheory
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [ValuationRing O] [Ring.DimensionLEOne O] [Field K] [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] (X XK : Scheme.{0}) (f : X ⟶ Sp O) (j : XK ⟶ X) (fK : XK ⟶ Sp K), IsPullback j fK f (spMap (algebraMap O K)) → Smooth f → QuasiCompact f → GeometricallyIntegral f → ∀ M : LB X, M.IsLB → ∀ σ : LB.Sec (M.pull j), (∃ i, σ.f i ≠ 0) → ∃ (c : K) (s : LB.Sec M), c ≠ 0 ∧ (∀ i, (j.app (M.U i)).hom (s.f i) = cst fK (j ⁻¹ᵁ M.U i) c * rs XK (le_pull M j le_rfl) (σ.f (fun _ => i))) ∧ ∃ x ∈ Out.nonzeroLocus s, f x = IsLocalRing.closedPoint O := by
  intro O K _ _ _ _ _ _ _ _ X XK f j fK H hs _ hg M hM σ hσ
  obtain ⟨x₀, hx₀⟩ := f.surjective (IsLocalRing.closedPoint O)
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.1 (show x₀ ∈ ⨆ i, M.U i from hM.cover ▸ trivial)
  obtain ⟨V₀, hV₀, c, b₀, hxV₀, hc, hb₀, y, hy, hfy⟩ := exists_of_eq H σ hσ i₀ hi₀ hx₀
  have key : ∀ i, ∃ s : Γ(X, M.U i), (j.app (M.U i)).hom s = AbLaw.cst fK (j ⁻¹ᵁ M.U i) c * loc σ i le_rfl := by
    intro i
    refine exists_extension H _ fun x hx => ?_
    by_cases hfx : f x = IsLocalRing.closedPoint O
    · obtain ⟨V, hV, d, b, hxV, hd, hb, hy'⟩ := exists_of_eq H σ hσ i hx hfx
      obtain ⟨r, hr⟩ := exists_eq_mul H σ hV₀ hV hd hb₀ hb ⟨x₀, hxV₀, hx₀⟩ hy'
      refine ⟨V, hV, AbLaw.cst f V r * b, hxV, ?_⟩
      rw [map_mul, map_mul, app_cst H.w, hb, rs_cst, rs_loc σ _ _ hV, hr, map_mul, _root_.mul_assoc]
    · obtain ⟨V, hV, b, hxV, hb⟩ := exists_of_ne H σ c i hx hfx
      refine ⟨V, hV, b, hxV, ?_⟩
      rw [hb, map_mul, rs_cst, rs_loc σ _ _ hV]
  choose s hs' using key
  refine ⟨c, ⟨s, fun i k => ?_⟩, hc, hs', y, ?_, hfy⟩
  · apply app_injective H
    change (j.app _).hom (rs X inf_le_left (s i)) = (j.app _).hom (_ * rs X inf_le_right (s k))
    rw [map_mul, app_rs, app_rs, hs', hs', map_mul, map_mul, rs_cst, rs_cst,
      rs_loc σ _ _ inf_le_left, rs_loc σ _ _ inf_le_right,
      loc_trans σ i k _ inf_le_right, rs_self]
    ring
  · refine TopologicalSpace.Opens.mem_iSup.2 ⟨i₀, ?_⟩
    have e : rs X hV₀ (s i₀) = b₀ := by
      apply app_injective H
      rw [app_rs, hs', hb₀, map_mul, rs_cst, rs_loc σ _ _ hV₀]
    rw [← e] at hy
    exact (mem_basicOpen_rs hV₀ _ (X.basicOpen_le _ hy)).1 hy
end GlobalTheory
