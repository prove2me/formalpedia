-- Prove2me | Definitions.hex_9e.hex_e5.Def_SourceProof_15c4253e585d18fad3860878
-- name    : SourceProof_15c4253e585d18fad3860878
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:39.077918+00:00
-- url     : https://prove2.me/theorems/9ee5dd16-df9b-4c35-b713-6bc1c1a972f4
-- title:
--   Source proof: mul upcrossings Before le integral add pos Part
-- statement:
--   This module preserves the source proof of mul upcrossings Before le integral add pos Part in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L170-L189

import Definitions.hex_d4.hex_61.Def_SourceProof_5122bc222e5a6295eba99477
import Definitions.hex_37.hex_50.Def_SourceProof_a5192821cf55d6ffddf3ace8
import Definitions.hex_61.hex_37.Def_SourceProof_c03a31f539676260fe3238a1
import Definitions.hex_15.hex_21.Def_SourceProof_c62814fa18df3f1630c0e9da_BM8fd8dc52
import Definitions.hex_9b.hex_e7.Def_SourceProof_ceeeabf2e648d9a4d6fbcd82_BM8fd8dc52
import Definitions.hex_c8.hex_fb.Def_SourceProof_faf84a9af9b324644154996f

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

theorem _root_.Prove2MeSourceProof.h_15c4253e585d18fad3860878 [OrderBot ι]
    (hX : StronglyAdapted 𝓕 X) (hab : a < b) (hF : ∀ s ∈ F, s ≤ t) (ω : Ω) :
    letI f : ℕ → Ω → ℝ := fun k ω ↦ X (finIdx F t k) ω
    haveI hadapt : StronglyAdapted (𝓕.indexComap (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF)) f :=
      fun j ↦ hX (finIdx F t j)
    letI S := elemPredSetOfSeq (W := upcrossingStrat a b f #F) (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) #F fun k _ ↦
      (hadapt.upcrossingStrat k).measurable
    (b - a) * (upcrossingsBefore a b f #F ω : ℝ)
      ≤ (S.indicator (1 : ℝ) ● X) t ω + (a - X t ω)⁺ := by
  let f : ℕ → Ω → ℝ := fun k ω ↦ X (ProbabilityTheory.finIdx F t k) ω
  have hadapt : StronglyAdapted (𝓕.indexComap (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF)) f :=
    fun j ↦ hX (ProbabilityTheory.finIdx F t j)
  let S := ProbabilityTheory.elemPredSetOfSeq (W := upcrossingStrat a b f #F) (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) #F fun k hk ↦
    (hadapt.upcrossingStrat k).measurable
  rw [_root_.Prove2MeSourceProof.h_c62814fa18df3f1630c0e9da (𝓕 := 𝓕) (X := X) #F (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) (_root_.Prove2MeSourceProof.h_5122bc222e5a6295eba99477 hF)
    (W := upcrossingStrat a b f #F) (fun k _ ω ↦ _root_.Prove2MeSourceProof.h_c03a31f539676260fe3238a1 a b f #F k ω)
    (fun k _ ↦ (hadapt.upcrossingStrat k).measurable) ω]
  have h1 := _root_.Prove2MeSourceProof.h_ceeeabf2e648d9a4d6fbcd82 (f := f) (N := #F) (ω := ω) hab
  have hfn : f #F ω = X t ω := by unfold f; rw [_root_.Prove2MeSourceProof.h_faf84a9af9b324644154996f le_rfl]
  rwa [hfn] at h1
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


