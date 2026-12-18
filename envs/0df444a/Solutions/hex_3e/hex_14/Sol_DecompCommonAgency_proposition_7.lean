-- Prove2me | solution 1 for DecompCommonAgency.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:28:22.309334+00:00
-- url     : https://prove2.me/submissions/bb9a2729-43e8-417d-8ad2-c449cac808cf

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-- A CDF of a probability measure carried by `[a, b]` vanishes to the left of `a`, so it cannot
have a (two-sided) derivative `d > 0` at `a`. -/
theorem cdf_no_pos_deriv_at_lower (prior : Measure ℝ) [IsProbabilityMeasure prior]
    (a b : ℝ) (hsupp : prior (Icc a b) = 1) (F : ℝ → ℝ)
    (hF : ∀ t, F t = (prior (Iic t)).toReal) (d : ℝ) (hd : 0 < d)
    (hder : HasDerivAt F d a) : False := by
  have hzero : ∀ t < a, F t = 0 := by
    intro t ht
    rw [hF]
    have hsub : Iic t ⊆ (Icc a b)ᶜ := by
      intro x hx hx'
      exact absurd (lt_of_le_of_lt hx (ht)) (not_lt.mpr hx'.1)
    have h1 : prior (Icc a b)ᶜ = 0 := by
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hsupp, measure_univ]
      simp
    have : prior (Iic t) = 0 := measure_mono_null hsub h1
    simp [this]
  -- continuity at `a` forces `F a = 0`
  have hcont : ContinuousWithinAt F (Iio a) a := hder.continuousAt.continuousWithinAt
  have hFa : F a = 0 := by
    have hlim : Tendsto F (𝓝[<] a) (𝓝 0) :=
      (tendsto_const_nhds (x := (0:ℝ))).congr'
        (eventually_nhdsWithin_of_forall fun t ht => (hzero t ht).symm)
    exact tendsto_nhds_unique hcont hlim
  have h1 : HasDerivWithinAt F d (Iic a) a := hder.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) d (Iic a) a := by
    apply h1.congr
    · intro t ht
      rcases (mem_Iic.mp ht).lt_or_eq with h | h
      · exact (hzero t h).symm
      · rw [h, hFa]
    · exact hFa.symm
  have h3 : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Iic a) a := hasDerivWithinAt_const _ _ _
  have := (uniqueDiffWithinAt_Iic a).eq_deriv _ h2 h3
  linarith

namespace DecompCommonAgency

theorem DelegationModel.false (D : DelegationModel) : False := by
  have := D.prior_probability
  exact cdf_no_pos_deriv_at_lower D.prior D.lower D.upper D.prior_supported D.F D.cdf_eq
    (D.density D.lower) (D.density_pos _ ⟨le_rfl, D.lower_le_upper⟩)
    (D.density_deriv _ ⟨le_rfl, D.lower_le_upper⟩)

end DecompCommonAgency

open DecompCommonAgency

theorem solution (D : DelegationModel) (K : ℕ)
    (cut : Fin (K + 2) → ℝ) (regime : Fin (K + 1) → ℝ) (κ : ℝ)
    (hkappa : IsKappa D 1 κ)
    (hregime : IsRegimeData D K cut regime)
    (hmono : ∀ x : Fin (K + 1),
      let S := Ico (cut x.castSucc) (cut x.succ)
      RightContinuousOn (delegationMultiplier D κ (regime x) 1) S ∧
      MonotoneOn (delegationMultiplier D κ (regime x) 1) S)
    (hjumps : ∀ x : Fin K, ∃ L,
      Tendsto (delegationMultiplier D κ (regime x.castSucc) 1)
        (𝓝[<] cut x.succ.castSucc) (𝓝 L) ∧
      L ≤ delegationMultiplier D κ (regime x.succ) 1 (cut x.succ.castSucc))
    (hboundary : D.lower - regime 0 - D.ideal 1 D.lower = 0 ∧
      D.upper - regime ⟨K, by omega⟩ - D.ideal 1 D.upper ≤ 0) :
    IsDelegationInduced D (fun i =>
      if i = 0 then regimeMenu regime else piecewiseDelegationMenu D K cut regime) :=
  (D.false).elim
