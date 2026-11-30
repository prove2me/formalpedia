-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:02.188604+00:00
-- url     : https://prove2.me/submissions/1f591996-b9a7-4648-b64a-44d481697a1b

import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
import Definitions.hex_b0.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut4
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
import Theorems.hex_19.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_int_mixed
import Theorems.hex_d3.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_integrable_of
import Theorems.hex_c3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beta_val
import Theorems.hex_7d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_dd_mem
import Theorems.hex_f5.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_half_ratio_le_segment_base_of_std
import Theorems.hex_e4.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_hs_ext
import Theorems.hex_ff.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_incc_dd
import Theorems.hex_c2.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_jcont_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (hIn : UnitaryGroupStructuralFacts) (hXi : XiExists) (hSm : StSmooth) (h1p : StCut1p) (h2 : StCut2) (hBI : StBetaInf)
    (hSB : StSymBeta) (h4c : StInvCC) (h0 : StSchurG) (h1 : StPairs) (h1' : StBeConv)
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X) (ha : aM k r ≤ X.a)
    {d : ℝ} (hd : IsFdegG D X d) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ F F' : Mat k r → (Wp →L[ℂ] Wp), InCC (X.a - AG k r - 1) 5 F → InCC (X.a - AG k r - 1) 5 F' →
      beta D F F' = (c : ℂ) * betaInf D F F')
    (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hγ : IsZFrame k r D.z γ) (C : X.Hs ≃ₗᵢ⋆[ℂ] X.Hs)
    (hC1 : ∀ g ∈ GV k r, ∀ x y : X.Hs, ⟪y, X.σ (th k r γ g) x⟫_ℂ = ⟪C x, X.σ g (C y)⟫_ℂ)
    (hCm : ∀ u ∈ Vfl X, C u ∈ VflA X (X.a - AG k r - 1))
    {a₁ a₂ b₁ b₂ : X.Hs} (ha₁ : a₁ ∈ DDinf D X) (ha₂ : a₂ ∈ DDinf D X) (hb₁ : b₁ ∈ DDinf D X)
    (hb₂ : b₂ ∈ DDinf D X) :
    (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp (beOp D X a₁ a₂) =
      (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp (beOp D X (C b₁) a₂) := by
  have hA := half_ratio_le_segment_base_of_std D.k_pos ha
  have ha0 : 0 ≤ X.a := le_trans (by unfold aM nR; positivity) ha
  have hV : ∀ u ∈ DDinf D X, u ∈ Vfl X := by
    rintro u ⟨φ, hφ, rfl⟩; exact dd_mem D X ha0 hφ
  have i11 := incc_dd hSm D X hD hX ha ha₁ hb₁
  have i22 := incc_dd hSm D X hD hX ha ha₂ hb₂
  have hI := beInt_integrable_of D X hD hX ha h0 h1 h1'
  apply hs_ext
  intro X₀
  have v1 := beta_val h1p h2 hBI hXi D X hD hd hA hcB (mc X a₁ b₁) a₁ b₁ a₂ b₂ X₀ (fun g _ => rfl) i11 i22
    (hI a₁ (hV _ ha₁) a₂ (hV _ ha₂)) (hI b₁ (hV _ hb₁) b₂ (hV _ hb₂))
  have v2 := beta_val h1p h2 hBI hXi D X hD hd hA hcB (mc X a₁ b₁ ∘ th k r γ) (C b₁) (C a₁) a₂ b₂ X₀
    (fun g hg => hC1 g hg a₁ b₁) ((h4c k r Wp D X hD hX γ hγ).2 _ 5 _ i11) i22
    (beInt_int_mixed D X hD hX ha h0 h1 h1' (hCm _ (hV _ hb₁)) (hV _ ha₂))
    (beInt_int_mixed D X hD hX ha h0 h1 h1' (hCm _ (hV _ ha₁)) (hV _ hb₂))
  have sym := hSB k r Wp D X hD hX γ hγ _ hA (jcont_of hIn D hA) (mc X a₁ b₁) (fun g => mc X a₂ b₂ g • X₀)
    i11 (h1p k r Wp _ 5 _ X₀ i22)
  rw [v1, v2] at sym
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.1.ne'
  exact ((div_left_inj' hd').1 (mul_left_cancel₀ hc' sym)).symm
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
