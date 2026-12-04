-- Prove2me | Definitions.hex_c4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:01:24.515322+00:00
-- url     : https://prove2.me/theorems/c44a4937-bce0-54e3-b38e-9f1498e819e3
-- title:
--   Hermitian Cocycle Integral Of Local
-- statement:
--   Definitions and structural lemmas for Hermitian Cocycle Integral Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianCocycleIntegralOfLocal.lean

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
noncomputable section
namespace GlobalTheory.CocIntLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
end GlobalTheory.CocIntLoc


