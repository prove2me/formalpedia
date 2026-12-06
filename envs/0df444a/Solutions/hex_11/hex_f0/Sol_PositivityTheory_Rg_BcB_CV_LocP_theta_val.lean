-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.LocP.theta_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:24:56.062906+00:00
-- url     : https://prove2.me/submissions/db7ddd62-8670-4e00-9cca-71db19ac2f9a

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
import Theorems.hex_d5.hex_d1.Thm_PositivityTheory_Rg_BcB_CV_LocP_conjT_eq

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.CV.LocP
theorem _root_.solution (g : GL (Fin n) ℂ) :
    GlobalTheory.Tw.theta g.val = (phiU n * thetaR (starRingEnd ℂ) n g * (phiU n)⁻¹).val := by
  rw [GlobalTheory.Tw.theta, ← Matrix.coe_units_inv, conjT_eq, inv_inv]
  rfl
end PositivityTheory.Rg.BcB.CV.LocP
