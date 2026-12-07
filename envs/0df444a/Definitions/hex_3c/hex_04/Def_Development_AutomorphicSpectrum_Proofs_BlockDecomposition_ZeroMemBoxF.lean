-- Prove2me | Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:08.504185+00:00
-- url     : https://prove2.me/theorems/3c04dbb8-c893-5120-a9e3-b781c2c08038
-- title:
--   Zero Mem Box F
-- statement:
--   Definitions and structural lemmas for Zero Mem Box F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZeroMemBoxF.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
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
namespace GlobalTheory.CompanionTheory.RedCov.Simple
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def boxF (ρ : ℝ) : Set (AF F) :=
  {a | (∀ w : InfinitePlace F, ‖a.1 w‖ ≤ ρ) ∧ a.2 ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F}
def boxE (ρ : ℝ) : Set (AF F ⊗[F] E) :=
  {x | ∀ k, (Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)).repr x k ∈ boxF F ρ}
end GlobalTheory.CompanionTheory.RedCov.Simple
end


