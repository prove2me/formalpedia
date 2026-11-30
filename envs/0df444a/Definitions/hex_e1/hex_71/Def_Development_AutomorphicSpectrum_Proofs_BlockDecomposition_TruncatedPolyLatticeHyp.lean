-- Prove2me | Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:25:59.736556+00:00
-- url     : https://prove2.me/theorems/e17163c8-4cb7-599d-b266-67cafcf3050b
-- title:
--   Truncated Poly Lattice Hyp
-- statement:
--   Definitions and structural lemmas for Truncated Poly Lattice Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedPolyLatticeHyp.lean

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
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
open DividedPowers CrystallineSemistableComparison.Pb Polynomial
namespace GlobalTheory.CompanionTheory.LatPolyB
variable (l : ℕ) [Fact l.Prime]
def quotX : (ℤ_[l][X] ⧸ Ideal.span {(X : ℤ_[l][X])}) ≃+* ℤ_[l] :=
  (Ideal.quotEquivOfEq (by simp)).trans (Polynomial.quotientSpanXSubCAlgEquiv (0 : ℤ_[l])).toRingEquiv
end GlobalTheory.CompanionTheory.LatPolyB


