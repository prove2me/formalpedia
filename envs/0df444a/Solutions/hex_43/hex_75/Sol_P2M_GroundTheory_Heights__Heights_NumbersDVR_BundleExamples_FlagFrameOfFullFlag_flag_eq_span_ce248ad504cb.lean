-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_flag_eq_span_ce248ad504cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:27.241267+00:00
-- url     : https://prove2.me/submissions/4409e38e-ffaa-4338-b33b-6d65fe81fd1c

import Mathlib
import Definitions.hex_1a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisMore
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
theorem _root_.solution {Ω : Type*} [Field Ω] {E : Type*} [AddCommGroup E] [Module Ω E]
    [FiniteDimensional Ω E] {N : ℕ} (Vs : Fin (N + 1) → Submodule Ω E) (mono : Monotone Vs)
    (dim : ∀ i, Module.finrank Ω (Vs i) = (i : ℕ)) (b : Fin N → E) (hb : LinearIndependent Ω b)
    (hmem : ∀ q, b q ∈ Vs q.succ) (j : Fin (N + 1)) :
    Vs j = Submodule.span Ω (b '' {q | (q : ℕ) < j}) := by
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
  have himg : b '' {q | (q : ℕ) < j} = Set.range (b ∘ Fin.castLE hj) := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Fin.castLE hj p, p.isLt, rfl⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q.succ ≤ j := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ]
      exact hq
    exact mono hq' (hmem q)
  · rw [himg, finrank_span_eq_card (hb.comp _ (Fin.castLE_injective hj)), Fintype.card_fin, dim]
end GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
