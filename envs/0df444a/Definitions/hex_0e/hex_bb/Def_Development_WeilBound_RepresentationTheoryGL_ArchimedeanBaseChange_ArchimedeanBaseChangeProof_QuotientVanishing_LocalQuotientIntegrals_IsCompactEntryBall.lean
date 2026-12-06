-- Prove2me | Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:50:40.187483+00:00
-- url     : https://prove2.me/theorems/0ebb4a71-ca28-57e9-bf33-a9cbabe4b3d2
-- title:
--   Is Compact Entry Ball
-- statement:
--   Definitions and structural lemmas for Is Compact Entry Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Theorems.hex_32.hex_af.Thm_GlobalTheory_Tw_Model_Phi_mul_transpose
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Tw_Model_transpose_mul_Phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped Pointwise
namespace PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}
def phiU (n : ℕ) : GL (Fin n) ℂ :=
  ⟨GlobalTheory.Tw.Phi n ℂ, (GlobalTheory.Tw.Phi n ℂ)ᵀ, GlobalTheory.Tw.Model.Phi_mul_transpose, GlobalTheory.Tw.Model.transpose_mul_Phi⟩
end PositivityTheory.Rg.BcB.CV.LocP
end


