-- Prove2me | solution 1 for GlobalTheory.T.harmonic_section_laplacian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:38:09.559779+00:00
-- url     : https://prove2.me/submissions/7c534b76-c855-4435-ab22-c5e9b00ffdb7

import Mathlib
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacian
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_f3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacianStatement
import Theorems.hex_d6.hex_ab.Thm_GlobalTheory_TorsionForm_FlatAcyc_harmonic_weitzenboeck


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (G K : Matrix (Fin g) (Fin g) ℂ) (hKG : Kᵀ * G = 2)
    (ψ : (Fin g → ℂ) → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (hdd : ∀ z a c, d10 (fun z' => d01 ψ z' (ev c)) z (ev a) = -(π : ℂ) * K a c)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : ContDiff ℝ 2 f) (hharm : ∀ z, fibreOp G ψ f z = 0)
    (z : Fin g → ℂ) (S : Finset (Fin (0 + 0 + g))),
    ∑ a, ∑ c, G a c * (d10 (fun z' => d01 (fun z'' => f z'' S) z' (ev c)) z (ev a) +
      d10 ψ z (ev a) * d01 (fun z'' => f z'' S) z (ev c)) = 2 * π * S.card * f z S := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.harmonic_weitzenboeck | exact GlobalTheory.TorsionForm.FlatAcyc.harmonic_weitzenboeck | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.harmonic_weitzenboeck <;> assumption)
end _root_.GlobalTheory.T
