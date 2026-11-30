-- Prove2me | solution 1 for GroundTheory.Global.reducePoint_pointMapRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:02.683182+00:00
-- url     : https://prove2.me/submissions/89f8322b-7f40-41c9-ae35-39546e0146e0

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_b6.hex_19.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionGauss
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
import Theorems.hex_40.hex_d8.Thm_GroundTheory_Global_pointMapRing_some
import Theorems.hex_5e.hex_ef.Thm_GroundTheory_Global_map_notMem_range
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian WeierstrassCurve.Affine
variable {𝒪₁ 𝒪₂ : Type*} [CommRing 𝒪₁] [IsDomain 𝒪₁] [IsDiscreteValuationRing 𝒪₁]
  [CommRing 𝒪₂] [IsDomain 𝒪₂] [IsDiscreteValuationRing 𝒪₂]
  (K₁ K₂ : Type*) [Field K₁] [Field K₂] [Algebra 𝒪₁ K₁] [IsFractionRing 𝒪₁ K₁] [Algebra 𝒪₂ K₂]
  [IsFractionRing 𝒪₂ K₂] {f : 𝒪₁ →+* 𝒪₂} [IsLocalHom f] {σ : K₁ →+* K₂}
  (hσ : σ.comp (algebraMap 𝒪₁ K₁) = (algebraMap 𝒪₂ K₂).comp f) (W : WeierstrassCurve 𝒪₁)
variable [W.IsElliptic] [DecidableEq K₁] [DecidableEq K₂] [DecidableEq (ResidueField 𝒪₁)]
  [DecidableEq (ResidueField 𝒪₂)]
namespace GroundTheory.Global
theorem _root_.solution (P : (curveK K₁ W).Point) :
    reducePoint K₂ (W.map f) (pointCongr (map_curveK_eq K₁ K₂ hσ W)
        (pointMapRing σ (W.map (algebraMap 𝒪₁ K₁)) P)) =
      pointCongr (map_curveRed_eq W)
        (pointMapRing (ResidueField.map f) (W.map (residue 𝒪₁)) (reducePoint K₁ W P)) := by
  rcases point_cases K₁ W P with rfl | ⟨X, Y, h, rfl, hX⟩ | ⟨x, y, h, rfl⟩
  · rw [reducePoint_zero, map_zero, map_zero, map_zero, map_zero, reducePoint_zero]
  · obtain ⟨h', e⟩ := pointMapRing_some σ (W.map (algebraMap 𝒪₁ K₁)) h
    rw [e, pointCongr_some, reducePoint_some_notMem K₂ (W.map f) _ (map_notMem_range K₁ K₂ hσ hX),
      reducePoint_some_notMem K₁ W h hX, map_zero, map_zero]
  · obtain ⟨h', e⟩ := pointMapRing_some σ (W.map (algebraMap 𝒪₁ K₁)) h
    have hx : σ (algebraMap 𝒪₁ K₁ x) = algebraMap 𝒪₂ K₂ (f x) := by
      rw [← RingHom.comp_apply, hσ, RingHom.comp_apply]
    have hy : σ (algebraMap 𝒪₁ K₁ y) = algebraMap 𝒪₂ K₂ (f y) := by
      rw [← RingHom.comp_apply, hσ, RingHom.comp_apply]
    have h₂ : (curveK K₂ (W.map f)).Nonsingular (algebraMap 𝒪₂ K₂ (f x))
        (algebraMap 𝒪₂ K₂ (f y)) := by
      have := (map_curveK_eq K₁ K₂ hσ W) ▸ h'
      rwa [hx, hy] at this
    have n₁ := nonsingular_residue_of_isElliptic K₁ W h.1
    have n₂ := nonsingular_residue_of_isElliptic K₂ (W.map f) h₂.1
    obtain ⟨n₁', e₁⟩ := pointMapRing_some (ResidueField.map f) (W.map (residue 𝒪₁)) n₁
    have e₂ : pointCongr (map_curveK_eq K₁ K₂ hσ W) (.some _ _ h') = .some _ _ h₂ := by
      rw [pointCongr_some, Point.some.injEq]
      exact ⟨hx, hy⟩
    rw [e, e₂, reducePoint_some_integral K₂ (W.map f) h₂ n₂, reducePoint_some_integral K₁ W h n₁,
      e₁, pointCongr_some, Point.some.injEq, ResidueField.map_residue, ResidueField.map_residue]
    exact ⟨rfl, rfl⟩
end GroundTheory.Global
