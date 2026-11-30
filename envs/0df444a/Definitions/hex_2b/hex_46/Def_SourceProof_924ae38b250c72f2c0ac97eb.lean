-- Prove2me | Definitions.hex_2b.hex_46.Def_SourceProof_924ae38b250c72f2c0ac97eb
-- name    : SourceProof_924ae38b250c72f2c0ac97eb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:44.814213+00:00
-- url     : https://prove2.me/theorems/2b46a7e0-2c9a-4b42-9f16-4764736ea8ed
-- title:
--   Source proof: mul integral upcrossings Before fin Idx le
-- statement:
--   This module preserves the source proof of mul integral upcrossings Before fin Idx le in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L191-L216

import Definitions.hex_c0.hex_c2.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F001_BM8fd8dc52
import Definitions.hex_9e.hex_e5.Def_SourceProof_15c4253e585d18fad3860878
import Definitions.hex_af.hex_f5.Def_SourceProof_2a8aafc9167b053f609af742_BM8fd8dc52
import Definitions.hex_37.hex_50.Def_SourceProof_a5192821cf55d6ffddf3ace8

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}


theorem _root_.Prove2MeSourceProof.h_924ae38b250c72f2c0ac97eb [OrderBot ι] [IsFiniteMeasure μ]
    (hX : Adapted 𝓕 X) (hXint : ∀ s, Integrable (X s) μ) {C : ℝ}
    (hC : ∀ S : ElementaryPredictableSet 𝓕, μ[(S.indicator 1 ● X) t] ≤ C)
    (hab : a < b) (hF : ∀ s ∈ F, s ≤ t) :
    (b - a) * ∫ ω, (upcrossingsBefore a b (fun k ↦ X (finIdx F t k)) #F ω : ℝ) ∂μ
      ≤ C + ∫ ω, (a - X t ω)⁺ ∂μ := by
  let f : ℕ → Ω → ℝ := fun k ω ↦ X (ProbabilityTheory.finIdx F t k) ω
  have hadapt : StronglyAdapted (𝓕.indexComap (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF)) f :=
    Adapted.stronglyAdapted <| fun j ↦ hX (ProbabilityTheory.finIdx F t j)
  let S := ProbabilityTheory.elemPredSetOfSeq (W := upcrossingStrat a b f #F) (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) #F fun k hk ↦
    (hadapt.upcrossingStrat k).measurable
  have hintS : Integrable ((S.indicator (1 : ℝ) ● X) t) μ :=
    _root_.Prove2MeSourceProof.h_2a8aafc9167b053f609af742 hXint S 1 t
  have hintmax : Integrable (fun ω ↦ (a - X t ω)⁺) μ :=
    (((integrable_const a).sub (hXint t))).pos_part
  have hintcount : Integrable (fun ω ↦ (upcrossingsBefore a b f #F ω : ℝ)) μ :=
    hadapt.integrable_upcrossingsBefore hab
  calc (b - a) * ∫ ω, (upcrossingsBefore a b f #F ω : ℝ) ∂μ
  _ = ∫ ω, (b - a) * (upcrossingsBefore a b f #F ω : ℝ) ∂μ := (integral_const_mul _ _).symm
  _ ≤ ∫ ω, ((S.indicator (1 : ℝ) ● X) t ω + (a - X t ω)⁺) ∂μ :=
    integral_mono (hintcount.const_mul _) (hintS.add hintmax)
      (_root_.Prove2MeSourceProof.h_15c4253e585d18fad3860878 hX.stronglyAdapted hab hF)
  _ = μ[(S.indicator (1 : ℝ) ● X) t] + ∫ ω, (a - X t ω)⁺ ∂μ := integral_add hintS hintmax
  _ ≤ C + ∫ ω, (a - X t ω)⁺ ∂μ := by gcongr; exact hC S
end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

end Selection

/-! ### Maximal inequality along finite time sets -/

section Maximal

variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name

end Maximal

/-! ## Maximal inequality for countable sets -/

section CountableEvents

variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]

end CountableEvents

end ProbabilityTheory


