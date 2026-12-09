-- Prove2me | solution 1 for Noba2021.Bridges.expectedVariationDyadic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:40.536149+00:00
-- url     : https://prove2.me/submissions/daa46602-70c6-42cc-b7c3-b5558ad9fb89

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_55.hex_f4.Thm_Noba2021_Bridges_expectedVariationFromMeshes
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) (K : ℝ≥0∞)
    (hX : ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun t => X t ω) (Ici s) s)
    (hm : ∀ s, Measurable (X s))
    (hed : ∀ s t : ℝ≥0, s ≤ t →
      (∫⁻ ω, edist (X s ω) (X t ω) ∂P) ≤ (↑(t-s) : ℝ≥0∞)*K) :
    (∫⁻ ω, eVariationOn (fun s => X s ω) (Icc 0 T) ∂P) ≤ (T : ℝ≥0∞)*K := by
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
  have hlim : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T,
      Tendsto (fun k => X (Q k s) ω) atTop (𝓝 (X s ω)) := by
    filter_upwards [hX] with ω ho
    intro s hs
    have hc := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s
    have hq : Tendsto (fun k => Q k s) atTop (𝓝[Ici s] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hconst : Tendsto (fun _ : ℕ => T) atTop (𝓝 T) := tendsto_const_nhds
        simpa only [Q,u,C,min_eq_right hs.2] using hconst.min hc
      · exact Eventually.of_forall (fun k => le_min hs.2 (hR k s))
    exact (ho s).tendsto.comp hq
  exact Noba2021.Bridges.expectedVariationFromMeshes X P T K Q u (fun k => C k T)
    (fun k => (hu k).comp (hC k)) hu himg (fun k => min_le_left _ _) hlim hm hed
