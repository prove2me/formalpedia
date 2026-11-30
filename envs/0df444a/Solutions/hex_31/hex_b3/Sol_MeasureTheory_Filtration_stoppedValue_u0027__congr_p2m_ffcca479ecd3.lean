-- Prove2me | solution 1 for MeasureTheory.Filtration.stoppedValue_u0027__congr_p2m_ffcca479ecd3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:41:46.086166+00:00
-- url     : https://prove2.me/submissions/e11893e1-d91b-48cf-989e-242867eddc8f

import Definitions.hex_2c.hex_40.Def_BrownianMotion_Auxiliary_StoppedValue_F000
import Mathlib.Tactic


/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Stopped value of a stochastic process

In mathlib, given a stochastic process `X : ι → Ω → E` and `τ : Ω → WithTop ι` a stopping time,
we define `stoppedValue X τ ω` as `X (τ ω)` if `τ ω ≠ ⊤`, and an arbitrary value otherwise.
This is not well suited in a number of context where `X` converges almost surely at infinity,
and we would expect the stopped value to be equal to the limit random variable when `τ ω = ⊤`
(this is for example true if `X` is a uniformly integrable martingale).

This limit process is always defined in mathlib as `𝓕.limitProcess X P`, with a default value
when it does not make sense. In this file we define `𝓕.stoppedValue' X τ P ω` to be equal
to `X (τ ω)` if `τ ω ≠ ⊤`, and `𝓕.limitProcess X P ω` otherwise.

-/

section

open MeasureTheory

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

open MeasureTheory.Filtration

section Def

/-! ### Definition of the stopped value -/

variable [TopologicalSpace E] [Zero E] [Preorder ι] {𝓕 : Filtration ι mΩ}

end Def

@[gcongr]
theorem _root_.solution [TopologicalSpace E] [Zero E] [T2Space E] [LinearOrder ι]
    {𝓕 : Filtration ι mΩ} (h : X ≡ᵐ[P] Y) :
    𝓕.stoppedValue' X τ P =ᵐ[P] 𝓕.stoppedValue' Y τ P  := by
  have h' : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := h
  have hl : 𝓕.limitProcess X P = 𝓕.limitProcess Y P := by
    have e : (fun g : Ω → E => StronglyMeasurable[⨆ n, 𝓕 n] g ∧ ∀ᵐ ω ∂P, Filter.Tendsto (fun n => X n ω) Filter.atTop (nhds (g ω)))
        = (fun g : Ω → E => StronglyMeasurable[⨆ n, 𝓕 n] g ∧ ∀ᵐ ω ∂P, Filter.Tendsto (fun n => Y n ω) Filter.atTop (nhds (g ω))) := by
      funext g
      refine propext (and_congr_right fun _ => Filter.eventually_congr ?_)
      filter_upwards [h'] with ω hω
      rw [show (fun n => X n ω) = (fun n => Y n ω) from funext fun n => hω n]
    classical
    unfold MeasureTheory.Filtration.limitProcess
    have gen : ∀ (p q : (Ω → E) → Prop), p = q → ∀ [Decidable (∃ g, p g)] [Decidable (∃ g, q g)],
        (if h : ∃ g, p g then Classical.choose h else (0 : Ω → E)) = (if h : ∃ g, q g then Classical.choose h else 0) := by
      intro p q hpq i1 i2
      subst hpq
      congr
    exact gen _ _ e
  filter_upwards [h'] with ω hω
  unfold MeasureTheory.Filtration.stoppedValue'
  rw [hl]
  split
  · rfl
  · exact hω _


