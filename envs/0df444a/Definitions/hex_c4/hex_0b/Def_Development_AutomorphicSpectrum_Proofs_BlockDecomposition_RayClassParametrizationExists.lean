-- Prove2me | Definitions.hex_c4.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassParametrizationExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassParametrizationExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:19:14.682558+00:00
-- url     : https://prove2.me/theorems/c40b6757-3661-5d32-b487-75a767990319
-- title:
--   Ray Class Parametrization Exists
-- statement:
--   Definitions and structural lemmas for Ray Class Parametrization Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassParametrizationExists.lean

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_b5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomain
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani


