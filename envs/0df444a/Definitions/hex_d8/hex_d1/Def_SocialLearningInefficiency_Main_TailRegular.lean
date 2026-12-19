-- Prove2me | Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular
-- name    : SocialLearningInefficiency_Main_TailRegular
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:13.424802+00:00
-- url     : https://prove2.me/theorems/d8d16eab-9e9a-5a7b-885a-89d011763e5d
-- title:
--   Two-sided tail regularity at zero
-- statement:
--   Tail regularity with exponent α>0 means that the unconditional CDF is eventually bounded above and below by positive finite constant multiples of q raised to α.
-- source:
--   arXiv:2602.08812v2, Tail regularity (§2.1), pp. 6-7 (PDF pp. 6-7)

import Definitions.hex_7d.hex_96.Def_SocialLearningInefficiency_Main_Model

noncomputable section

namespace SocialLearningInefficiency.Main

/-- A genuine two-sided positive finite power order at zero. -/
def PowerTailAtZero (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < δ ∧
    ∀ q : ℝ, 0 < q → q < δ →
      c * Real.rpow q α ≤ f q ∧ f q ≤ C * Real.rpow q α

/-- Tail regularity `F(q) = Θ(q^α)` from pp. 6–7. -/
def TailRegular {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ) : Prop :=
  0 < α ∧ PowerTailAtZero (unconditionalCDF m) α

end SocialLearningInefficiency.Main


