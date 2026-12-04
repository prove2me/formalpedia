-- Prove2me | Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaCutFTendsto
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaCutFTendsto
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:33.978581+00:00
-- url     : https://prove2.me/theorems/50c0e108-d3b1-5c1c-8609-322ee772ede9
-- title:
--   Beta Cut FTendsto
-- statement:
--   Definitions and structural lemmas for Beta Cut FTendsto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BetaCutFTendsto.lean

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace GlobalTheory.BetaCutLimit
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end GlobalTheory.BetaCutLimit
namespace GlobalTheory
end GlobalTheory


