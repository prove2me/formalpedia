-- Prove2me | Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:03:39.323042+00:00
-- url     : https://prove2.me/theorems/ff25afe2-4b47-5a0e-80b6-9cf175d95941
-- title:
--   Integral Gl Reduction Mod Prime
-- statement:
--   Definitions and structural lemmas for Integral Gl Reduction Mod Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace GlobalTheory
section RedGL
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}
noncomputable def redGLMat (P : HeightOneSpectrum (𝓞 E)) (κ : Sp E n ≃ₗ[E] Sp E n) :
    Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal) :=
  Matrix.of fun i j => redP P (κ (Pi.single j 1) i)
end RedGL
end GlobalTheory


