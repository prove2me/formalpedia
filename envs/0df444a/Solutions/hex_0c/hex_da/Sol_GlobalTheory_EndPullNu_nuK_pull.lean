-- Prove2me | solution 1 for GlobalTheory.EndPullNu.nuK_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:26:54.053939+00:00
-- url     : https://prove2.me/submissions/8699f27f-d192-4053-9b53-86ba6141f2b1

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_7b.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NuChainPf
import Definitions.hex_db.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtDone
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_52.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_Imports
import Definitions.hex_18.hex_19.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullbackValuationNormPel
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPullByEndOfPullRel
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_EndPullNu_exists_pullRel_tie
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_EndPullNu_isPullByEnd_of_pullRel
import Theorems.hex_9e.hex_86.Thm_GlobalTheory_EndPullNu_norm_or_trivial
import Theorems.hex_8a.hex_7c.Thm_GlobalTheory_EndPullNu_regular_of_pullRel
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_bc.hex_38.Thm_GlobalTheory_IntegralSection_main
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_PullEveryLevel_expands_pull_every_level
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_5e.hex_3e.Thm_GlobalTheory_pullbackValuation_norm_pel
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_30.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n1e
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.PullbackSections IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndPullNu
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
theorem solution [IsAdicComplete (maximalIdeal V) V] [CharZero V]
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {t : SAB H (Sp V)} (P : PELUnif (maximalIdeal V) t) {ϖ : V} (hϖ : Irreducible ϖ) {Q : P.D.toPre.X → ℤ}
    (hQ : QForm.IsQ P.D.toPre ϖ Q) {vK : AddValuation (FractionRing V) (WithTop ℚ)}
    (hv : ValOver ϖ (FractionRing V) vK) {tK : SAB H (Sp (FractionRing V))} (m : SABMap tK t (Out.jK V))
    (w : LB.Iso tK.PP.L (t.PP.L.pull m.φ)) (hw : RigIso m w) (π : 𝓞 E) (a b : ℕ) (ha : 0 < a)
    {a' b' : ℤ} (ea : a' = a) (eb : b' = b) {f : tK.G ⟶ tK.G} (ef : f = tK.act.act π)
    {μ' : 𝟙_ (Over (Sp (FractionRing V))) ⊗ tK.G ⟶ tK.G} (eμ : μ' = snd _ _ ≫ f)
    (F₁ : LB.Sec (LPow tK.G tK.PP.L b' (𝟙_ (Over (Sp (FractionRing V))))))
    (h₁ : LB.Sec (LPow tK.G tK.PP.L a' (𝟙_ (Over (Sp (FractionRing V))))))
    (α₀ : LB.Gen (LB.LinComb tK.PP.L (K := Fin 2) ![𝟙 tK.G.left, f.left] ![a', -b']))
    (α : LB.Gen (LB.LinComb tK.PP.L (K := Fin 2) ![(snd (𝟙_ (Over (Sp (FractionRing V)))) tK.G).left, μ'.left]
      ![a', -b']))
    (h0 : NuK P Q vK m w b (zCast tK.G eb F₁)) (hα : α₀.IsGen) (hn : IsNormEnd tK.G tK.PP f a' b' α₀)
    (hc : LB.Gen.Corr tK.PP.L _ _ _ _ α
      (LB.pullGen tK.PP.L _ _ α₀ (snd (𝟙_ (Over (Sp (FractionRing V)))) tK.G).left))
    (htw : IsTwistPull tK.G tK.PP.L (lift (fst _ _) μ') μ' (lift_snd _ _) a' b' α F₁ h₁) :
    NuK P Q vK m w a (zCast tK.G ea h₁) := by
  subst ea eb ef eμ
  letI := H.starRing
  obtain ⟨s, F, hs, hF, hν⟩ := h0
  obtain ⟨s', hs', hrel⟩ := exists_pullRel_tie m w hw P π a b F₁ h₁ α₀ α hα hn hc htw s hs
  obtain ⟨F', hF', huniq⟩ := (P.U.expand a ha).1 s'
  refine ⟨s', F', hs', hF', ?_⟩
  rcases norm_or_trivial m w hw.1 P π a b ha α₀ hα with ⟨N, hN, hb, hπ, rfl⟩ | ⟨hG, hX⟩
  · have hπ' : π * star π = (N : 𝓞 E) := hπ
    obtain ⟨F'', h₁, h₂⟩ := GlobalTheory.PullEveryLevel.expands_pull_every_level GlobalTheory.abelianSchemeLaws_all.1 P π N hπ' hN hb
      s F hF s' (isPullByEnd_of_pullRel P.U _ b N hN s s' hrel)
    rw [← huniq F'' h₁]
    exact (GlobalTheory.pullbackValuation_norm_pel V ϖ hϖ P.D Q hQ _ vK hv (𝓞 E) P.oD H.w0 P.w0 π N hN hπ'
      (by rw [_root_.mul_comm]; exact hπ') b hb F F'' h₂ 0).1 hν
  · obtain ⟨σ, hσ⟩ := GlobalTheory.IntegralSection.main V ϖ hϖ P.D vK hv P.A t.G P.U.toUnifPre b s F hF
      (n1e V ϖ hϖ P.D Q hQ _ vK b F hν)
    obtain ⟨σ', hσ'⟩ := regular_of_pullRel hG P.U.LG _ a b s s' hrel σ hσ
    obtain ⟨g, -, hg⟩ := GlobalTheory.ExpInt.main V ϖ hϖ P.D P.A t.G P.U.toUnifPre a σ' s' hσ' F' hF'
    intro χ
    obtain rfl : χ = 0 := Subsingleton.elim _ _
    rw [QForm.Q_zero hϖ P.D hQ]
    simp only [Int.cast_zero, zero_div, add_zero]
    refine ⟨1, fun _ => 1, fun _ => g 0, fun _ => F'.s 0, fun _ => hg 0, fun _ => by simp, fun j => ?_⟩
    simp [DegPre.constBF]
