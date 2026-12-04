-- Prove2me | Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:20:43.159247+00:00
-- url     : https://prove2.me/theorems/e328a555-cc83-5609-83b0-a41fa392c497
-- title:
--   Quasicoherent Sup Sections
-- statement:
--   Definitions and structural lemmas for Quasicoherent Sup Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuasicoherentSupSections.lean

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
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
namespace GlobalTheory.CompanionTheory.GE.SupSecs
variable {X : Scheme.{0}} {E : X.Modules}
def sumMap (S T : Subobject E) : (S : X.Modules) ⊞ (T : X.Modules) ⟶ E :=
  biprod.desc S.arrow T.arrow
end GlobalTheory.CompanionTheory.GE.SupSecs
namespace GlobalTheory.CompanionTheory.GE
end GlobalTheory.CompanionTheory.GE


