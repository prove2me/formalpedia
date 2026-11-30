-- Prove2me | solution 1 for GlobalTheory.T.ideal_line_lattice_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:36.430809+00:00
-- url     : https://prove2.me/submissions/e4a4dc2f-7f82-428d-835f-7d4ae9d22bc8

import Mathlib
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_88.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndexStatement
import Theorems.hex_c1.hex_8a.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_saturatedLine_eq_ideal_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : Submodule (𝓞 K) (Fin n → K)), M.FG → Submodule.span K (M : Set (Fin n → K)) = ⊤ → ∀ v : Fin n → K, v ≠ 0 → ∃ (I : Ideal (𝓞 K)) (d : 𝓞 K), I ≠ ⊥ ∧ d ≠ 0 ∧ (∀ t ∈ I, ((t : K) / (d : K)) • v ∈ M) ∧ genIndex (M ⊓ (Submodule.span K (Set.range fun _ : Fin 1 => v)).restrictScalars (𝓞 K)).toAddSubgroup (Submodule.span (𝓞 K) (Set.range fun _ : Fin 1 => v)).toAddSubgroup = |((Algebra.norm ℚ (d : K) : ℚ) : ℝ)| / (I.absNorm : ℝ) := by
  first | exact @GlobalTheory.CompanionTheory.Adelic.SatLine.saturatedLine_eq_ideal_div | exact GlobalTheory.CompanionTheory.Adelic.SatLine.saturatedLine_eq_ideal_div | (intros; apply GlobalTheory.CompanionTheory.Adelic.SatLine.saturatedLine_eq_ideal_div <;> assumption)
end _root_.GlobalTheory.T
