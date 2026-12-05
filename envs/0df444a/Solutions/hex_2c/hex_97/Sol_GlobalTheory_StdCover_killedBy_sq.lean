-- Prove2me | solution 1 for GlobalTheory.StdCover.killedBy_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:21.460797+00:00
-- url     : https://prove2.me/submissions/70a66c9c-fb31-4db6-a5b1-0b52637723bf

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
import Theorems.hex_8c.hex_55.Thm_GlobalTheory_StdCover_comp_act_natCast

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
theorem solution {T : Over Xo.X} {t : T ⟶ Xo.univ.t.G} (h₁ : KilledBy Xo l.Mb (t ^ l.M)) {J : Ideal (𝓞 E)}
    (hJ : J ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤) (h₂ : KilledBy Xo J t) : KilledBy Xo (l.Mb ^ 2) t := by
  let K : Ideal (𝓞 E) :=
    { carrier := {a | t ≫ Xo.univ.t.act.act a = 1}
      add_mem' := fun {a b} ha hb => by
        show t ≫ _ = 1
        rw [Xo.univ.t.act.add, MonObj.comp_mul, show t ≫ _ = 1 from ha, show t ≫ _ = 1 from hb, _root_.mul_one]
      zero_mem' := by
        show t ≫ _ = 1
        rw [← Nat.cast_zero, comp_act_natCast, pow_zero]
      smul_mem' := fun r a ha => by
        have := Xo.univ.t.act.hom r
        show t ≫ _ = 1
        rw [smul_eq_mul, mul_comm, Xo.univ.t.act.mul, ← Category.assoc, show t ≫ _ = 1 from ha, MonObj.one_comp] }
  have k₁ : Ideal.span {(l.M : 𝓞 E)} * l.Mb ≤ K := Ideal.span_singleton_mul_le_iff.2 fun a ha => by
    show t ≫ _ = 1
    rw [Xo.univ.t.act.mul, ← Category.assoc, comp_act_natCast, h₁ a ha]
  have k₂ : J ≤ K := h₂
  show l.Mb ^ 2 ≤ K
  rw [← Ideal.mul_top (l.Mb ^ 2), ← hJ, Ideal.mul_sup]
  refine sup_le (Ideal.mul_le_right.trans k₂) (le_of_eq_of_le ?_ k₁)
  rw [← l.prod, sq, mul_right_comm]
