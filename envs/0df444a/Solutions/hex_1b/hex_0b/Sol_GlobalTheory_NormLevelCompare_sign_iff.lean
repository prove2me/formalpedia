-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.sign_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:14.733295+00:00
-- url     : https://prove2.me/submissions/17c7ea35-be48-4386-a909-1d72040877f7

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_15.hex_cd.Thm_GlobalTheory_NormLevelCompare_ringHom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
omit [IsCMField E] [NumberField E]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {σ : K →+* ℂ}
    (hσ : σ δ = Complex.I * (Real.sqrt d : ℂ)) (ξ : E) :
    (∀ τ : E →+* ℂ, τ.comp (algebraMap K E) = σ → 0 < (τ ξ).im) ↔
      ∀ τ : E →+* ℂ, τ (algebraMap K E δ) = Complex.I * (Real.sqrt d : ℂ) → 0 < (τ ξ).im :=
  forall_congr' fun τ => imp_congr_left
    ⟨fun h => by rw [← hσ, ← h]; rfl, fun h => ringHom_ext hK (h.trans hσ.symm)⟩
end GlobalTheory.NormLevelCompare
