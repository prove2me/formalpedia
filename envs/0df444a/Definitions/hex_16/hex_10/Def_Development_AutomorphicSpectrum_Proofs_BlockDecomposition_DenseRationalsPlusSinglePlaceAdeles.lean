-- Prove2me | Definitions.hex_16.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdeles
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdeles
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:23:57.121257+00:00
-- url     : https://prove2.me/theorems/161016a4-bde6-5e58-910e-f6783897fd1d
-- title:
--   Dense Rationals Plus Single Place Adeles
-- statement:
--   Definitions and structural lemmas for Dense Rationals Plus Single Place Adeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseRationalsPlusSinglePlaceAdeles.lean

import Mathlib
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise Topology
open IsDedekindDomain NumberField
namespace GlobalTheory.CompanionTheory.AddSA
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.AddSA


