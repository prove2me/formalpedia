-- Prove2me | solution 1 for Kyprianou.Ch05.positiveScaleRatioLimitsPowerV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:07:05.874646+00:00
-- url     : https://prove2.me/submissions/b85689f1-6b0d-4d33-917a-6d13bb5336b2

import Theorems.hex_a2.hex_ff.Thm_Kyprianou_Ch05_positiveMonotoneMultiplicativePowerV1
import Theorems.hex_73.hex_35.Thm_Kyprianou_Ch05_positiveRatioLimitsExtendV1
import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false
/-- All positive scale ratio limits of a monotone sublinear scaling function form a regular power. -/
theorem solution (Phi : Real → Real) (l : Filter Real) [NeBot l]
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ x, 0 < x → 0 < Phi x)
    (hscale : ∀ a, 0 < a → Tendsto (fun x => a*x) l l)
    (hm : MonotoneOn Phi (Ioi 0))
    (hb : ∀ a x, 1 ≤ a → 0 < x → Phi (a*x) ≤ a*Phi x)
    (h : ∀ a, 1 ≤ a → ∃ r : Real, 0 < r ∧
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds r)) :
    ∃ alpha ∈ Icc (0 : Real) 1, ∀ a, 0 < a →
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds (a^alpha)) := by
  classical
  have H := Kyprianou.Ch05.positiveRatioLimitsExtendV1 Phi l hp hPhi hscale h
  choose g hg hlim using H
  let G : Real → Real := fun a => if ha : 0 < a then g a ha else 0
  have hpos (a : Real) (ha : 0 < a) : 0 < G a := by
    simpa only [G,dif_pos ha] using hg a ha
  have hT (a : Real) (ha : 0 < a) :
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds (G a)) := by
    simpa only [G,dif_pos ha] using hlim a ha
  have hmul (a b : Real) (ha : 0 < a) (hb : 0 < b) : G (a*b) = G a*G b := by
    have hh := ((hT a ha).comp (hscale b hb)).mul (hT b hb)
    apply tendsto_nhds_unique (hT (a*b) (mul_pos ha hb))
    apply hh.congr'
    filter_upwards [hp] with x hx
    change (Phi (a*(b*x))/Phi (b*x))*(Phi (b*x)/Phi x) = Phi ((a*b)*x)/Phi x
    rw [mul_assoc a b x]
    field_simp [(hPhi (b*x) (mul_pos hb hx)).ne',(hPhi x hx).ne']
  have hmono : MonotoneOn G (Ioi 0) := by
    intro a ha b hb hab
    apply le_of_tendsto_of_tendsto (hT a ha) (hT b hb)
    filter_upwards [hp] with x hx
    apply div_le_div_of_nonneg_right _ (hPhi x hx).le
    exact hm (mul_pos ha hx) (mul_pos hb hx) (mul_le_mul_of_nonneg_right hab hx.le)
  have hbound (a : Real) (ha : 1 ≤ a) : G a ≤ a := by
    apply le_of_tendsto (hT a (zero_lt_one.trans_le ha))
    filter_upwards [hp] with x hx
    exact (div_le_iff₀ (hPhi x hx)).2 (hb a x ha hx)
  obtain ⟨alpha,hα,hG⟩ := Kyprianou.Ch05.positiveMonotoneMultiplicativePowerV1 G hpos
    hmono hmul hbound
  exact ⟨alpha,hα,fun a ha => hG a ha ▸ hT a ha⟩
