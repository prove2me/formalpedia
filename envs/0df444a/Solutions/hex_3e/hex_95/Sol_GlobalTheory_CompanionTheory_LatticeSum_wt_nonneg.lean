-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeSum.wt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:19:02.455057+00:00
-- url     : https://prove2.me/submissions/0cc84b86-662e-46ba-b663-8162701608a8

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_db.hex_b4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailExtra
import Definitions.hex_5f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum
namespace GlobalTheory.CompanionTheory.LatticeSum
theorem _root_.solution (k : ℤ) : 0 ≤ wt k := by
  unfold wt; positivity
end GlobalTheory.CompanionTheory.LatticeSum
