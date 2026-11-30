-- Prove2me | solution 1 for GlobalTheory.LieTwo.lie_free_near_two_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:30.051198+00:00
-- url     : https://prove2.me/submissions/b773b6e5-3061-4cf3-b477-26764100e552

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Theorems.hex_8c.hex_c0.Thm_GlobalTheory_LieTwo_isLieBasis_bcVec_iff
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_LieTwo_exists_global
import Theorems.hex_be.hex_bb.Thm_GlobalTheory_LieTwo_exists_global_two
import Theorems.hex_1b.hex_70.Thm_GlobalTheory_LieLoc_lie_locally_free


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
open GlobalTheory GlobalTheory.LieTwo
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LieTwo
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (n : ℕ),
      SmoothOfRelativeDimension n G.hom → ∀ p q : PrimeSpectrum R,
        ∃ r : R, r ∉ p.asIdeal ∧ r ∉ q.asIdeal ∧ ∃ v : Fin n → (epsR (Localization.Away r) ⟶
          (Over.pullback (spMap (algebraMap R (Localization.Away r)))).obj G), IsLieBasis v := by
  intro R _ G _ _ n h p q
  have : Smooth G.hom := SmoothOfRelativeDimension.smooth n G.hom
  obtain ⟨a, ha, e, he⟩ := LieLoc.lie_locally_free R G n h p
  obtain ⟨b, hb, f, hf⟩ := LieLoc.lie_locally_free R G n h q
  obtain ⟨w, hw, h₁⟩ := exists_global he
  obtain ⟨u, hu, h₂⟩ := exists_global hf
  obtain ⟨r, h₃, h₄, v, hv, h₅⟩ := exists_global_two hw hu p q ha hb h₁ h₂
  exact ⟨r, h₃, h₄, _, (isLieBasis_bcVec_iff hv).2 h₅⟩
end GlobalTheory.LieTwo
