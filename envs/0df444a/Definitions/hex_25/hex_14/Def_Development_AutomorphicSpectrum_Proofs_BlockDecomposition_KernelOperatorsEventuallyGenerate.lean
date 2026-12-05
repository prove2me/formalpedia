-- Prove2me | Definitions.hex_25.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsEventuallyGenerate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsEventuallyGenerate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T22:50:14.0145+00:00
-- url     : https://prove2.me/theorems/2514b6f9-f6d2-5087-8fc2-2b5280b4bff0
-- title:
--   Kernel Operators Eventually Generate
-- statement:
--   Definitions and structural lemmas for Kernel Operators Eventually Generate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelOperatorsEventuallyGenerate.lean

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_4b.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsSpanEventually
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE.UV
variable {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)}
variable (M T) in

def kerι (e : ℕ) : kerSeq M T e ⟶ M e := kernel.ι (T (Fin.last k) e)
end GlobalTheory.CompanionTheory.GE.UV


