-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.CoefPolyPf.span_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:24:20.788155+00:00
-- url     : https://prove2.me/submissions/bcea04ed-6dfd-48c4-a5b0-3d2ca4841416

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
import Theorems.hex_05.hex_83.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_gen_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
theorem _root_.solution {Φ Ψ : Mat n → KG ε → ℂ} (hΦ : Φ ∈ Submodule.span ℂ (Gen (ε := ε)))
    (hΨ : Ψ ∈ Submodule.span ℂ (Gen (ε := ε))) : Φ * Ψ ∈ Submodule.span ℂ (Gen (ε := ε)) := by
  have := Submodule.mul_mem_mul hΦ hΨ
  rw [Submodule.span_mul_span] at this
  exact Submodule.span_mono gen_mul this
end GlobalTheory.PsCo.PcEF.CoefPolyPf
