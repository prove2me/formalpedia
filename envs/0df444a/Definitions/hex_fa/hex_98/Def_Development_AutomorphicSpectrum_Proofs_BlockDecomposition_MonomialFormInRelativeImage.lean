-- Prove2me | Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:09.558832+00:00
-- url     : https://prove2.me/theorems/fa986f8c-355b-57ad-94f2-31a844bf8503
-- title:
--   Monomial Form In Relative Image
-- statement:
--   Definitions and structural lemmas for Monomial Form In Relative Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
def eps (K : Type) [Field K] {n d : ℕ} (k : Fin d) : E n d → Ω[Lr K n d⁄K]
  | Sum.inl _ => 0
  | Sum.inr j => if j = k then 0 else lam K (wv k (Sum.inr k))
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup


