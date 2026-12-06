-- Prove2me | solution 2 for GlobalTheory.T.cuspidal_constant_term_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:20.422481+00:00
-- url     : https://prove2.me/submissions/a6e32823-fc12-42e3-84ad-0e4ec5f52990

import Mathlib
import Definitions.hex_dc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmall
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_94.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmallStatement
import Theorems.hex_44.hex_ed.Thm_GlobalTheory_CompanionTheory_RapidDecay_norm_le_of_unipRad_variation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ φ : GAd σ J → ℂ, (∀ γ ∈ ratPts σ J, ∀ g, φ (γ * g) = φ g) → Continuous φ → IsCuspidal σ J φ → ∀ (k : ℕ) (Cc : Matrix (Fin n) (Fin k) E), 0 < k → GlobalTheory.UAut.IsIsoCols σ J Cc → ∀ (g : GAd σ J) (e : ℝ), (∀ m ∈ unipRad σ J Cc, ‖φ (m * g) - φ g‖ ≤ e) → ‖φ g‖ ≤ e := by
  first | exact @GlobalTheory.CompanionTheory.RapidDecay.norm_le_of_unipRad_variation | exact GlobalTheory.CompanionTheory.RapidDecay.norm_le_of_unipRad_variation | (intros; apply GlobalTheory.CompanionTheory.RapidDecay.norm_le_of_unipRad_variation <;> assumption)
end _root_.GlobalTheory.T
