-- Prove2me | solution 1 for DiscreteGroups.T1.G.growth_of_ellipticFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:22.063527+00:00
-- url     : https://prove2.me/submissions/c93dcb25-e3d3-4938-ab3b-681aeb1f9326

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_e0.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RGrowthPiJ
import Definitions.hex_ef.hex_c6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CutTailC
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
attribute [local instance] borelH
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution (hE : D4.EllFormula2J) (hS : SFun) (hD : DomOne) (hK : KerSplit) (hU : UncutHalf)
    (hT : CutTail2) : GrowthPiJ := by
  intro E _ _ _ _ n hn _ _ _ _ μ₁ _ μ₂ _
  obtain ⟨F₁, F₂, D, h₁, h₂, hcut, hmu⟩ := hD E n μ₁ μ₂
  refine ⟨D, hmu, ?_⟩
  intro π hπ ι _ Φ₁ Φ₂ T₁ T₂ M r₀ r₁ ε a1 a2 hfin b1 b2 hr₀ hr₁ hε
  obtain ⟨C₀, hC₀, hell⟩ := hE E n 0
  obtain ⟨k₁, k₂, hv, C, N, hb⟩ := hS E n 0 D ι Φ₁ Φ₂ T₁ T₂ M a1 a2 b1 b2
  obtain ⟨C'₀, hT'⟩ := hT E n hn D π hπ ι Φ₁ Φ₂ T₁ T₂ M k₁ k₂ r₀ r₁ ε a1 a2 hfin b1 b2 hv hr₀ hr₁ hε
  obtain ⟨Ct, hCt⟩ := hT' (max C₀ C'₀) (le_max_right _ _)
  have hC'0 : 0 ≤ max C₀ C'₀ := le_trans hC₀ (le_max_left _ _)
  refine ⟨max (|C| * (1 + max C₀ C'₀ * (1 + r₀ + r₁)) ^ N) |Ct|, N, fun k U Φ t c1 c2 hU1 hU2 c3 ht => ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr : 0 ≤ r₀ + k * r₁ := by positivity
  have hg : 1 + (r₀ + k * r₁) ≤ (1 + k) * (1 + r₀ + r₁) := by
    nlinarith [mul_nonneg hk hr₀, mul_nonneg hk hr₁]
  have hτ0 : 0 ≤ max C₀ C'₀ * ((1 + k) * (1 + r₀ + r₁)) := by positivity
  have hτC : C₀ * (1 + (r₀ + k * r₁)) ≤ max C₀ C'₀ * ((1 + k) * (1 + r₀ + r₁)) :=
    mul_le_mul (le_max_left _ _) hg (by positivity) hC'0
  have e1 : ellSum2 μ₁ μ₂ (trM Φ M) = ∫ x, lInt D k₁ k₂ (max C₀ C'₀ * ((1 + k) * (1 + r₀ + r₁))) U x ∂D.ν := by
    rw [← hell μ₁ μ₂ F₁ F₂ _ _ _ h₁ h₂ c3 hr hτC, ← hcut]
    exact (hb _ hτ0 U).2.2 Φ c1 c2
  obtain ⟨Uπ, hpi, -, hsplit⟩ := hK E n D π ι k₁ k₂ _ C N (fun V => ⟨(hb _ hτ0 V).1, (hb _ hτ0 V).2.1⟩) U hU1 hU2
  obtain ⟨-, hhalf⟩ := hU E n hn D π hπ ι Φ₁ Φ₂ T₁ T₂ M k₁ k₂ a1 a2 hfin b1 b2 hv U Uπ Φ t c1 c2 hpi ht
  have htail := hCt k U Uπ Φ c1 c2 hpi c3
  rw [e1, ← hhalf]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hsplit htail).trans (add_le_add ?_ ?_))
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc C * (1 + max C₀ C'₀ * ((1 + k) * (1 + r₀ + r₁))) ^ N
        ≤ |C| * (1 + max C₀ C'₀ * ((1 + k) * (1 + r₀ + r₁))) ^ N :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((1 + max C₀ C'₀ * (1 + r₀ + r₁)) * (1 + k)) ^ N := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) (abs_nonneg C)
          nlinarith [mul_nonneg hC'0 hk]
      _ = |C| * (1 + max C₀ C'₀ * (1 + r₀ + r₁)) ^ N * (1 + k) ^ N := by rw [mul_pow, mul_assoc]
      _ ≤ max (|C| * (1 + max C₀ C'₀ * (1 + r₀ + r₁)) ^ N) |Ct| * (1 + k) ^ N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h1 : Ct ≤ max (|C| * (1 + max C₀ C'₀ * (1 + r₀ + r₁)) ^ N) |Ct| := (le_abs_self Ct).trans (le_max_right _ _)
    have h0 : 0 ≤ ‖U‖ * ε ^ k := by positivity
    calc Ct * ‖U‖ * ε ^ k = Ct * (‖U‖ * ε ^ k) := by ring
      _ ≤ max (|C| * (1 + max C₀ C'₀ * (1 + r₀ + r₁)) ^ N) |Ct| * (‖U‖ * ε ^ k) := mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by ring
end DiscreteGroups.T1.G
