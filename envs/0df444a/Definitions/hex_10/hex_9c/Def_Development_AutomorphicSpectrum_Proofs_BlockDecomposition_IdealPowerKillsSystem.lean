-- Prove2me | Definitions.hex_10.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerKillsSystem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerKillsSystem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:37:15.38686+00:00
-- url     : https://prove2.me/theorems/109c9b2c-95ca-535b-b85e-e0cc8a8388ae
-- title:
--   Ideal Power Kills System
-- statement:
--   Definitions and structural lemmas for Ideal Power Kills System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPowerKillsSystem.lean

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_35.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherent
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
namespace GlobalTheory.CompanionTheory.GE.Globalize
variable {X : Scheme.{0}}
def killIdeal {E : X.Modules} (D : Subobject E) (S : ℕ → Subobject E) (V : X.Opens) :
    Ideal Γ(X, V) :=
  ⨅ n, (secsSub (S n) V).colon (secs D V)
end GlobalTheory.CompanionTheory.GE.Globalize
namespace GlobalTheory.CompanionTheory.GE.Globalize
variable {X : Scheme.{0}}
end GlobalTheory.CompanionTheory.GE.Globalize
namespace GlobalTheory.CompanionTheory.GE.Globalize
end GlobalTheory.CompanionTheory.GE.Globalize


