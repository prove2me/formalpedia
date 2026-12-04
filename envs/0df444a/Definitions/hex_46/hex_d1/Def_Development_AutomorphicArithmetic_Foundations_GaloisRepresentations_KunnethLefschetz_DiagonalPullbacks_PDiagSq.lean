-- Prove2me | Definitions.hex_46.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_PDiagSq
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_PDiagSq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T21:02:56.819151+00:00
-- url     : https://prove2.me/theorems/46d14016-c941-55c2-82cc-b193eb30eace
-- title:
--   PDiag Sq
-- statement:
--   Definitions and structural lemmas for PDiag Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/PDiagSq.lean

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.EtaleTrace
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz.Di
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
end UpperTheory.Gal.KunnethLefschetz.Di


