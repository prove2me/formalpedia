-- Prove2me | Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesCuspidalCharacterGLFin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesCuspidalCharacterGLFin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:00:47.047228+00:00
-- url     : https://prove2.me/theorems/a188fd74-ca3c-58dc-ac52-60269ae1fa52
-- title:
--   Hyperplane Fixer Sum Vanishes Cuspidal Character GLFin
-- statement:
--   Definitions and structural lemmas for Hyperplane Fixer Sum Vanishes Cuspidal Character GLFin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesCuspidalCharacterGLFin.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
namespace GlobalTheory.Shin.FreeCusp
end GlobalTheory.Shin.FreeCusp
namespace GlobalTheory.Shin.FreeCusp
variable {F : Type} [Field F]
def hyp {m : ℕ} (l : Fin m) : Submodule F (Fin m → F) := LinearMap.ker (LinearMap.proj l)
def dg {m : ℕ} (l : Fin m) (d : F) : Matrix (Fin m) (Fin m) F := Matrix.diagonal fun i => if i = l then d else 1
end GlobalTheory.Shin.FreeCusp
namespace GlobalTheory.Shin.FreeCusp
end GlobalTheory.Shin.FreeCusp
namespace GlobalTheory.Shin
end GlobalTheory.Shin
end


