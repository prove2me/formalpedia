-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.coverPin_iff_covPin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:01.915724+00:00
-- url     : https://prove2.me/submissions/270a1820-38c6-45f0-b8fa-f8f6d808a415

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
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_CoverPinCompare_coverPin_iff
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
    (hg : ∀ t, IsTwist H (Q t) (xi t) ∧ Nat.Coprime (primeUnder (Q t)) l.M) (dδ : Tup → DeltaDat Xo c n) :
    (∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
      CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
        XiValues (dδ t) σ (modulus H (Q t)) (xi t) ∧ (dδ t).φδ = fun _ => 1 := by
  have hne : Dw.p ≠ Dw.q := fun e => by obtain ⟨k, hk⟩ := ho; omega
  have key := fun t => coverPin_iff hs ho.pos (dδ t) σ (hg t).1 (I t)
  constructor
  · intro h
    have h' := fun t => (key t).1 ⟨(hg t).2, h t⟩
    exact ⟨fun t => ⟨(h' t).1.1, (h' t).1.2.1.trans hA, (h' t).1.2.2.2⟩, fun t => (h' t).2⟩
  · rintro ⟨h, h'⟩ t
    exact ((key t).2 ⟨⟨(h t).1, (h t).2.1.trans hA.symm, overBase_of_ne hne hA _, (h t).2.2⟩, h' t⟩).2
