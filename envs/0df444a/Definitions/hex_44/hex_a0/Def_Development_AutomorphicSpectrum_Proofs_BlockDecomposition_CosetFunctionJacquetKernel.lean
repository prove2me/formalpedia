-- Prove2me | Definitions.hex_44.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionJacquetKernel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionJacquetKernel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:00.300151+00:00
-- url     : https://prove2.me/theorems/44a060bf-cbe3-5ba0-9a45-88e524b441e1
-- title:
--   Coset Function Jacquet Kernel
-- statement:
--   Definitions and structural lemmas for Coset Function Jacquet Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetFunctionJacquetKernel.lean

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer.CosetKer
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
def topCol (i t : ℕ) (x : Fin i → k) : Multiplicative (Fin (i + t) → k) :=
  Multiplicative.ofAdd (topV k i t x)
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer.CosetKer
end


