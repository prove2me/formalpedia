-- Prove2me | solution 1 for Noba2021.Bridges.adaptedVariationFromDyadic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:41:02.778827+00:00
-- url     : https://prove2.me/submissions/99da552e-0253-4c92-afeb-d68665c2926c

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_d9.hex_9e.Thm_Noba2021_Bridges_measurableVariationFromMeshes
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hX : ∀ ω s, ContinuousWithinAt (fun t => X t ω) (Ici s) s)
    (hm : ∀ s ≤ T, Measurable (X s)) :
    Measurable (fun ω => variationOnFromTo (fun t => X t ω) univ 0 T) := by
  let C (k : ℕ) (s : ℝ≥0) := Nat.ceil ((s : ℝ) * (2 : ℝ)^k)
  let u (k i : ℕ) : ℝ≥0 := min T ((i : ℝ≥0)/(2 : ℝ≥0)^k)
  let Q (k : ℕ) (s : ℝ≥0) := u k (C k s)
  have hp (k : ℕ) : 0 < (2 : ℝ≥0)^k := by positivity
  have hp' (k : ℕ) : 0 < (2 : ℝ)^k := by positivity
  have hC (k : ℕ) : Monotone (C k) := by
    intro a b hab
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (hp' k).le)
  have hu (k : ℕ) : Monotone (u k) := by
    intro a b hab
    exact min_le_min_left T (div_le_div_of_nonneg_right (by exact_mod_cast hab) (hp k).le)
  have hmap (k : ℕ) : MapsTo (Q k) (Icc 0 T) (Icc 0 T) :=
    fun s _ => ⟨bot_le,min_le_left _ _⟩
  have hR (k : ℕ) (s : ℝ≥0) :
      s ≤ (C k s : ℝ≥0)/(2 : ℝ≥0)^k := by
    rw [le_div_iff₀ (hp k)]
    unfold C
    exact_mod_cast Nat.le_ceil ((s : ℝ) * (2 : ℝ)^k)
  have hQT (k : ℕ) : Q k T = T := min_eq_left (hR k T)
  have himg (k : ℕ) : Q k '' Icc 0 T = u k '' Iic (C k T) := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨C k s,hC k hs.2,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases lt_or_eq_of_le (show j ≤ C k T from hj) with hj' | rfl
      · have hJ : (j : ℝ) < (T : ℝ)*(2 : ℝ)^k := (Nat.lt_ceil).mp hj'
        have ht : (j : ℝ≥0)/(2 : ℝ≥0)^k ≤ T := by
          rw [div_le_iff₀ (hp k)]
          exact_mod_cast hJ.le
        let s : ℝ≥0 := (j : ℝ≥0)/(2 : ℝ≥0)^k
        have hcs : C k s = j := by
          unfold C s
          push_cast
          rw [div_mul_cancel₀ _ (hp' k).ne',Nat.ceil_natCast]
        exact ⟨s,⟨bot_le,ht⟩,by simp [Q,hcs]⟩
      · exact ⟨T,⟨bot_le,le_rfl⟩,rfl⟩
  have hlim (ω : Ω) (s : ℝ≥0) (hs : s ∈ Icc 0 T) :
      Tendsto (fun k => X (Q k s) ω) atTop (𝓝 (X s ω)) := by
    have hc := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s
    have hq : Tendsto (fun k => Q k s) atTop (𝓝[Ici s] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hconst : Tendsto (fun _ : ℕ => T) atTop (𝓝 T) := tendsto_const_nhds
        simpa only [Q,u,C,min_eq_right hs.2] using hconst.min hc
      · exact Eventually.of_forall (fun k => le_min hs.2 (hR k s))
    exact (hX ω s).tendsto.comp hq
  have he := Noba2021.Bridges.measurableVariationFromMeshes X T Q u (fun k => C k T)
    (fun k => (hu k).comp (hC k)) hmap hu himg hlim hm
  convert ENNReal.measurable_toReal.comp he using 1
  funext ω
  rw [variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ T from bot_le), univ_inter]
  rfl
