-- Prove2me | solution 1 for GlobalTheory.T.integralUnipotent_corner_entry_mem_idealLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:15:01.097236+00:00
-- url     : https://prove2.me/submissions/75480b0a-5a5a-4ccd-9e13-c7c8db5bf688

import Mathlib
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCornerEntryMemIdealLattice
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_73.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCornerEntryMemIdealLatticeStatement
import Theorems.hex_1c.hex_46.Thm_GlobalTheory_SnMass_VolN_corner_entry_mem_ideLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ γ ∈ GN (σ : E →+* E) J Λ P, ∀ p : UTr r, (fun w => gM A γ w (eI k r p.1.1) (esI k r p.1.2)) ∈ ideLat (dInv E (r - p.1.1.val) * dInv E (r - p.1.2.val)) (s p.1.1 * s p.1.2) := by
  first | exact @GlobalTheory.SnMass.VolN.corner_entry_mem_ideLat | exact GlobalTheory.SnMass.VolN.corner_entry_mem_ideLat | (intros; apply GlobalTheory.SnMass.VolN.corner_entry_mem_ideLat <;> assumption)
end _root_.GlobalTheory.T
