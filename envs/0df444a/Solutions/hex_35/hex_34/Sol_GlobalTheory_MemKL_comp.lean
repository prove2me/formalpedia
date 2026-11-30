-- Prove2me | solution 1 for GlobalTheory.MemKL.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:48:04.970812+00:00
-- url     : https://prove2.me/submissions/e22e1109-d6e2-4a05-9fdd-e3e8429b5511

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
namespace GlobalTheory
namespace MemKL
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T T' : Over S} {x : T ⟶ A}
    (hx : MemKL A L x) (u : T' ⟶ T) : MemKL A L (u ≫ x) := by
  intro p
  obtain ⟨V, hV, c, hc⟩ := hx (u.left p)
  refine ⟨u.left ⁻¹ᵁ V, hV, ?_⟩
  let U : T' ⊗ A ⟶ T ⊗ A := lift (fst T' A ≫ u) (snd T' A)
  have k₁ : U ≫ fst T A = fst T' A ≫ u := lift_fst _ _
  have k₂ : U ≫ snd T A = snd T' A := lift_snd _ _
  have k₃ : U ≫ ((fst T A ≫ x) * snd T A) = (fst T' A ≫ u ≫ x) * snd T' A := by
    rw [MonObj.comp_mul, k₂, ← Category.assoc, k₁, Category.assoc]
  obtain ⟨n, hn⟩ : ∃ n : ((fst T' A).left ⁻¹ᵁ (u.left ⁻¹ᵁ V)).toScheme ⟶ ((fst T A).left ⁻¹ᵁ V).toScheme,
      n ≫ ((fst T A).left ⁻¹ᵁ V).ι = ((fst T' A).left ⁻¹ᵁ (u.left ⁻¹ᵁ V)).ι ≫ U.left :=
    ⟨IsOpenImmersion.lift _ (((fst T' A).left ⁻¹ᵁ (u.left ⁻¹ᵁ V)).ι ≫ U.left) (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (congrArg (fun q => q.left y.1 ∈ V) k₁).mpr y.2), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨c₁, h₁⟩ := gen_chartPull (chartPullIn L _ _ _) c hc
  refine gen_chartPull (chartPullOut L _ _ _ _ fun k => ?_) _ (pullGen_isGen _ _ _ c₁ h₁ n)
  show n ≫ _ ≫ _ = _
  rw [← Category.assoc n, hn, Category.assoc]
  fin_cases k
  exacts [congrArg (fun q => _ ≫ q.left) k₃, congrArg (fun q => _ ≫ q.left) k₂]
end MemKL
end GlobalTheory
