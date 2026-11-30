-- Prove2me | Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:46.336727+00:00
-- url     : https://prove2.me/theorems/7aa1b3c3-d091-5066-8594-42067abd3996
-- title:
--   PCoord Q
-- statement:
--   Definitions and structural lemmas for PCoord Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]
def incl (n : ℕ) : (Fin n → 𝓞 E) →ₗ[𝓞 E] (Fin n → E) := (Algebra.linearMap (𝓞 E) E).compLeft (Fin n)
def psi {n : ℕ} (G : Matrix (Fin n) (Fin n) E) : (Fin n → 𝓞 E) →ₗ[𝓞 E] (Fin n → E) :=
  ((Matrix.mulVecLin G⁻¹).restrictScalars (𝓞 E)).comp (incl n)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]
abbrev P0 (n : ℕ) : Submodule (𝓞 E) (Fin n → E) := LinearMap.range (incl (E := E) n)
def Between {n : ℕ} (G : Matrix (Fin n) (Fin n) E) : Set (Submodule (𝓞 E) (Fin n → E)) :=
  {C | P0 n ≤ C ∧ C ≤ LinearMap.range (psi G) ∧ C.FG}
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
end


