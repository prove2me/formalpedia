-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hilb.kmap_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:50:50.508811+00:00
-- url     : https://prove2.me/submissions/13d95d8f-dbab-4b4b-897d-754128693901

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
import Theorems.hex_df.hex_a7.Thm_GlobalTheory_CompanionTheory_Hilb_mem_datum_space_iff_range
import Theorems.hex_02.hex_8b.Thm_GlobalTheory_CompanionTheory_Hilb_isKTypeOf_range
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.Hilb
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ)
    (hD : Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) (V1 ε Ψ))
    (hU : ∀ S : Submodule ℂ (L2 ε), S ≤ Hlam ε Ψ T.w →
      Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) S → S = V1 ε Ψ)
    (B : T.V →ₗ[ℂ] L2 ε) (hB : ∀ (k : S7.KG ε) (v : T.V), B (T.op k v) = rreg ε (S7.toMK k) (B v))
    (hrange : ∀ v, B v ∈ Hlam ε Ψ T.w)
    (horth : ∀ v v' : T.V, inner ℂ (B v') (uniformisationL2 ε Ψ T.w v) = 0) : B = 0 := by
  by_contra hB0
  have hK := isKTypeOf_range hP hD B hB hB0
  have hle : LinearMap.range B ≤ Hlam ε Ψ T.w := by
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hy
    exact hrange v
  have heq := hU _ hle hK
  apply hB0
  refine LinearMap.ext fun v => ?_
  have hv : B v ∈ V1 ε Ψ := by
    rw [← heq]
    exact LinearMap.mem_range.2 ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := (mem_datum_space_iff_range hP _).1 hv
  have h0 : inner ℂ (B v) (B v) = 0 := by
    have h1 := horth u v
    rwa [← hu] at h1
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.1 h0
end GlobalTheory.CompanionTheory.Hilb
