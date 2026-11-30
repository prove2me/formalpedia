-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_gauss_integralBasisBound_3f5bc994c654
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:06.470352+00:00
-- url     : https://prove2.me/submissions/bfcbc1d1-440d-47a7-9631-8d3e7be5ce5e

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution : IntegralBasisBound Gauss.Em 1 := by
  refine ⟨Fin 2, inferInstance, ![1, ⟨Gauss.ζ, Gauss.ζ_isIntegral⟩],
    by rw [Fintype.card_fin, Gauss.finrank_Em], ?_, ?_⟩
  · have he : (fun i => ((![1, ⟨Gauss.ζ, Gauss.ζ_isIntegral⟩] : Fin 2 → 𝓞 Gauss.Em) i : Gauss.Em)) =
        ![1, Gauss.ζ] := by
      ext i; fin_cases i <;> rfl
    rw [he, LinearIndependent.pair_iff]
    intro s t hst
    simp only [Algebra.smul_def, eq_ratCast, mul_one] at hst
    have h2 := congrArg (Algebra.trace ℚ Gauss.Em) hst
    rw [Gauss.trace_rep, map_zero] at h2
    have hs : s = 0 := by linarith
    refine ⟨hs, ?_⟩
    rw [hs, Rat.cast_zero, zero_add] at hst
    have := (mul_eq_zero.mp hst).resolve_right (Gauss.hζ.ne_zero (by norm_num))
    exact_mod_cast this
  · intro i σ
    fin_cases i
    · simp
    · show ‖σ Gauss.ζ‖ ≤ 1
      rcases Gauss.emb_ζ σ with h | h <;> simp [h]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
