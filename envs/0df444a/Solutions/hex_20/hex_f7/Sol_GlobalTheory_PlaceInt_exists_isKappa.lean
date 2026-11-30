-- Prove2me | solution 1 for GlobalTheory.PlaceInt.exists_isKappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:33:38.633081+00:00
-- url     : https://prove2.me/submissions/3c039772-3741-443a-82b0-36bc76fb8652

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_92.hex_d6.Thm_GlobalTheory_PlaceInt_Kappa_mp_pt
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_act_eq_zero
import Theorems.hex_83.hex_5a.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_sumP_eq_zero
import Theorems.hex_68.hex_95.Thm_GlobalTheory_PlaceInt_Kappa_hq_sum
import Theorems.hex_9e.hex_ea.Thm_GlobalTheory_PlaceInt_Kappa_ev_hL
import Theorems.hex_9f.hex_29.Thm_GlobalTheory_PlaceInt_Kappa_matV_eq_sumP
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.PlaceInt.Kappa
namespace GlobalTheory.PlaceInt
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB V d O) (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] [IsFractionRing V K] (h : PS K 2 d) (w0 : O), B.IsCanonGauge K h → ∀ (n : ℕ) (mu : Matrix (Fin n) (Fin n) O) (N : ℕ), (∀ j k, ∑ i, star (mu i j) * mu i k = if j = k then (N : O) else 0) → ∃ κ : PS V n d, IsKappa B K h w0 mu N κ ∧ MvPowerSeries.constantCoeff κ = 1 := by
  intro V _ _ _ _ _ d O _ _ B K _ _ _ _ h w0 hh n mu N hmu
  have hi : Function.Injective (algebraMap V K) := IsFractionRing.injective V K
  have hx : ∀ j : Fin n, GP (pt V (n := n) d j) := fun j => gp_pt j
  have key := hq_sum hi hh w0 mu N hmu (fun j => pt V (n := n) d j) hx
  have hmem : (∑ b : Fin n, ev (n := n) ![fun i => FB.toK K (matV B mu (fun j => pt V (n := n) d j) b i)] (B.hL K h w0)
      - (N : K) • ∑ b : Fin n, ev (n := n) ![pt K d b] (B.hL K h w0)) ∈ intLog K hi n d := by
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sub, sub_eq_zero, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_sum, map_sum]
    convert key using 2 with b _
    · rw [matV_eq_sumP B mu _ hx b, hq,
        ← ev_hL w0 (constantCoeff_sumP_eq_zero B fun j => gp_comp1 _ _ (constantCoeff_act_eq_zero B _) (hx j))]
      rfl
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hq, ← ev_hL w0 (hx b), mp_pt]
  obtain ⟨h0, κ, hκ⟩ := hmem
  exact ⟨κ, hκ, cc_eq_one K hi _ h0 κ hκ⟩
end GlobalTheory.PlaceInt
