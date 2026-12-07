-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Simple.zero_mem_boxF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:27:23.078491+00:00
-- url     : https://prove2.me/submissions/30386c9d-1610-4f33-a253-9581383c27f0

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.RedCov.Simple
theorem _root_.solution {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : AF F) ∈ boxF F ρ :=
  ⟨fun w => by rw [show (0 : AF F).1 w = 0 from rfl, norm_zero]; exact hρ, zero_mem _⟩
end GlobalTheory.CompanionTheory.RedCov.Simple
