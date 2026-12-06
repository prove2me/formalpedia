-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.exists_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:26.817944+00:00
-- url     : https://prove2.me/submissions/26832a5a-bb9b-4d5f-a29d-7f4957e589b9

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_2e.hex_e3.Thm_GlobalTheory_CoverPinCompare_coverPin_iff_covPin
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
variable [StarRing (𝓞 E)]
variable {Tup : Type} (σ : c.F →+* ℂ) (Q : Tup → Finset (Ideal (𝓞 E))) (xi : Tup → (Ideal (𝓞 E) →*₀ c.F))
  (I : Tup → Ideal (𝓞 E))
theorem solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (ho : Odd (Dw.p + Dw.q)) (hA : l.A = 1)
    (hg : ∀ t, IsTwist H (Q t) (xi t) ∧ Nat.Coprime (primeUnder (Q t)) l.M) :
    (∃ dδ : Tup → DeltaDat Xo c n, ∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
      ∃ dδ : Tup → DeltaDat Xo c n, CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
        XiValues (dδ t) σ (modulus H (Q t)) (xi t) := by
  constructor
  · rintro ⟨dδ, h⟩
    obtain ⟨h1, h2⟩ := (coverPin_iff_covPin σ Q xi I hs ho hA hg dδ).1 h
    exact ⟨dδ, h1, fun t => ⟨(h2 t).1, (h2 t).2.1, (h2 t).2.2.1⟩⟩
  · rintro ⟨dδ, h1, h2⟩
    exact ⟨fun t => { dδ t with φδ := fun _ => 1 }, (coverPin_iff_covPin σ Q xi I hs ho hA hg _).2
      ⟨h1, fun t => ⟨(h2 t).1, (h2 t).2.1, (h2 t).2.2, rfl⟩⟩⟩
