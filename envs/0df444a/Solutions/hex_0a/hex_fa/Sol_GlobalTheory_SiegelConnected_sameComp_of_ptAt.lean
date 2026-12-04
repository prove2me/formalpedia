-- Prove2me | solution 1 for GlobalTheory.SiegelConnected.sameComp_of_ptAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:49:50.246483+00:00
-- url     : https://prove2.me/submissions/30089dda-3335-4959-ac26-843961671401

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPeriodLevelOfSiegelPointStatement
import Definitions.hex_3f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointOfPerLev
import Definitions.hex_8a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponentStatement
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyStandardLevelPointsSameComponent
import Theorems.hex_08.hex_6c.Thm_GlobalTheory_SiegelConnected_convex_siegel
import Theorems.hex_27.hex_a9.Thm_GlobalTheory_SiegelConnected_sameComp_symm
import Theorems.hex_4f.hex_0c.Thm_GlobalTheory_SiegelConnected_sameComp_trans
import Theorems.hex_b0.hex_e8.Thm_GlobalTheory_SiegelConnected_mem_siegel_of_ptAt
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_KeyFam_exists_point_of_perLev
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e1.hex_e3.Thm_GlobalTheory_T_exists_periodLevel_of_siegel_point
import Theorems.hex_d3.hex_18.Thm_GlobalTheory_T_siegelFamily_nearbyPeriods_same_component
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SiegelConnected
variable {o : Type} [CommRing o] {S : Scheme.{0}} {s : S ⟶ Sp o} {σ : o →+* ℂ}
namespace GlobalTheory.SiegelConnected
theorem _root_.solution : Out.Laws → Out.Laws2 → ThetaUnifAV → GlobalTheory.TorusAlgebraic → ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k → Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ (τ τ' : Matrix (Fin h) (Fin h) ℂ) (p q : Sp ℂ ⟶ F.X), p ≫ F.s = spMap σ → q ≫ F.s = spMap σ → PtAt F.univ p τ → PtAt F.univ q τ' → SameComp F.s σ p q := by
  intro hL hL2 hT hA h k K _ ζ σ F hh hk hodd hζ τ τ' p q hp hq hpτ hqτ
  have hopen := GlobalTheory.T.siegelFamily_nearbyPeriods_same_component hL hL2 hT h k K ζ σ F hh hk hodd hζ
  have hex : ∀ t : Matrix (Fin h) (Fin h) ℂ, t.IsSymm ∧ (t.map Complex.im).PosDef →
      ∃ r : Sp ℂ ⟶ F.X, r ≫ F.s = spMap σ ∧ PtAt F.univ r t := by
    rintro t ⟨ht, ht'⟩
    obtain ⟨P, lev, hP⟩ := GlobalTheory.T.exists_periodLevel_of_siegel_point hT hA h k t ht ht'
    obtain ⟨r, φ, hr, hsq, hlev⟩ := GlobalTheory.KeyFam.exists_point_of_perLev hL h k K ζ σ F hh hk hodd hζ P t lev hP
    exact ⟨r, hr, P, lev, φ, hP, hsq, hlev⟩
  have key := (convex_siegel h).isPreconnected.induction₂'
    (fun t t' => ∀ r : Sp ℂ ⟶ F.X, r ≫ F.s = spMap σ → PtAt F.univ r t →
      ∃ r' : Sp ℂ ⟶ F.X, r' ≫ F.s = spMap σ ∧ PtAt F.univ r' t' ∧ SameComp F.s σ r r')
    (by
      intro x hx
      obtain ⟨r₀, hr₀, hr₀x⟩ := hex x hx
      obtain ⟨N, hN, HN⟩ := hopen x r₀ hr₀ hr₀x
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with y hyN hy
      refine ⟨fun r hr hrx => ?_, fun r hr hry => ⟨r₀, hr₀, hr₀x, HN y hyN r hr hry⟩⟩
      obtain ⟨r', hr', hr'y⟩ := hex y hy
      exact ⟨r', hr', hr'y, sameComp_trans (HN x (mem_of_mem_nhds hN) r hr hrx)
        (sameComp_symm (HN y hyN r' hr' hr'y))⟩)
    (by
      intro x y z _ _ _ hxy hyz r hr hrx
      obtain ⟨r', hr', hr'y, h₁⟩ := hxy r hr hrx
      obtain ⟨r'', hr'', hr''z, h₂⟩ := hyz r' hr' hr'y
      exact ⟨r'', hr'', hr''z, sameComp_trans h₁ h₂⟩)
    (mem_siegel_of_ptAt hpτ) (mem_siegel_of_ptAt hqτ)
  obtain ⟨q', hq', hq'τ, h₁⟩ := key p hp hpτ
  obtain ⟨N, hN, HN⟩ := hopen τ' q hq hqτ
  exact sameComp_trans h₁ (HN τ' (mem_of_mem_nhds hN) q' hq' hq'τ)
end GlobalTheory.SiegelConnected
