-- Prove2me | solution 1 for GlobalTheory.StdCover.pulls_of_uu
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:27.408881+00:00
-- url     : https://prove2.me/submissions/fabbe522-230f-4ef7-86ff-a8266d87e0a7

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueEqChartValue
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullback
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortThetaValueFieldEqMapSubfieldData
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValue
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_PlaceInt_moves_of_pulls
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
import Theorems.hex_ba.hex_2e.Thm_GlobalTheory_PullComp_pulls_mul
import Theorems.hex_8c.hex_55.Thm_GlobalTheory_StdCover_comp_act_natCast
import Theorems.hex_d4.hex_e5.Thm_GlobalTheory_StdCover_natCast_mul_bar
import Theorems.hex_77.hex_73.Thm_GlobalTheory_existsUnique_moves
import Theorems.hex_b8.hex_50.Thm_GlobalTheory_existsUnique_pulls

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StdCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂}
theorem solution {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {M κ : ℕ} (hN : Odd (M * κ)) (s : SecN Xo x 1)
    {z t : ptO Xo x ⟶ Xo.univ.t.G} (hz : z ^ (M * κ) = 1) (ht : t ^ (M * κ) ^ 2 = 1) (ht' : (t ^ κ) ^ M ^ 2 = 1)
    {F G} (hF : IsUUOver Xo.univ.t.G Xo.univ.t.PP (M * κ) s z t F)
    (hG : IsUUOver Xo.univ.t.G Xo.univ.t.PP M s 1 (t ^ κ) G) :
    Pulls Xo (κ : 𝓞 E) (sqN Xo M G) (sqN Xo (M * κ) F) := by
  have hM : Odd M := (Nat.odd_mul.1 hN).1
  have hz2 : z ^ (M * κ) ^ 2 = 1 := by rw [sq, pow_mul, hz, one_pow]
  obtain ⟨F₀, F₁, a₁, a₂, a₃⟩ := ((uu_through_moves E H Dw l Xo S x _ hN s).1 z t F hz2 ht).1 hF
  obtain ⟨G₀, G₁, b₁, b₂, b₃⟩ := ((uu_through_moves E H Dw l Xo S x _ hM s).1 1 _ G (one_pow _) ht').1 hG
  have mv := fun (k : ℕ) (hk : Odd k) => GlobalTheory.existsUnique_moves E H Dw l Xo S x k hk
  obtain rfl : G₁ = G₀ := (mv _ hM.pow 1 (one_pow _) G₀).1.unique b₂ (mv _ hM.pow 1 (one_pow _) G₀).2
  have a₄ : Moves Xo z F₀ F₀ := moves_of_pulls E H Dw l Xo S x ((M * κ : ℕ) : 𝓞 E) ((M * κ) ^ 2) 1 _
    (natCast_mul_bar H _) (_root_.one_mul _).symm hN.pow 1 z ((comp_act_natCast z _).trans hz) hz2 s s F₀ F₀
    (mv 1 odd_one 1 (one_pow _) s).2 a₁ a₁
  obtain rfl : F₁ = F₀ := (mv _ hN.pow z hz2 F₀).1.unique a₂ a₄
  have pl := fun F => GlobalTheory.existsUnique_pulls E H Dw l Xo S x (κ : 𝓞 E) (κ ^ 2) (M ^ 2) ((M * κ) ^ 2)
    (natCast_mul_bar H _) (mul_pow _ _ _) F
  obtain ⟨A, hA, -⟩ := pl G₁
  obtain ⟨B, hB, -⟩ := pl (sqN Xo M G)
  have hA' := GlobalTheory.PullComp.pulls_mul E H Dw l Xo S x _ _ _ _ _ s G₁ A b₁ hA
  rw [← Nat.cast_mul] at hA'
  obtain rfl : A = F₁ := (GlobalTheory.existsUnique_pulls E H Dw l Xo S x _ ((M * κ) ^ 2) 1 ((M * κ) ^ 2)
    (natCast_mul_bar H _) (_root_.one_mul _).symm s).unique hA' a₁
  have hm := moves_of_pulls E H Dw l Xo S x (κ : 𝓞 E) (κ ^ 2) (M ^ 2) _ (natCast_mul_bar H _) (mul_pow _ _ _) hN.pow
    _ t (comp_act_natCast t κ) ht _ _ A B b₃ hA hB
  rwa [(mv _ hN.pow t ht A).1.unique a₃ hm]
