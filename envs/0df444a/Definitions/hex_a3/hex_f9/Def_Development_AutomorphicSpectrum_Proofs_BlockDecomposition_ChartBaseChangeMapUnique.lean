-- Prove2me | Definitions.hex_a3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUnique
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:47:25.951157+00:00
-- url     : https://prove2.me/theorems/a3f9c9dc-cbe5-5b22-8418-34e32982f649
-- title:
--   Chart Base Change Map Unique
-- statement:
--   Definitions and structural lemmas for Chart Base Change Map Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartBaseChangeMapUnique.lean

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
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
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaUnique
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}
variable (K n d) in

def tau : Bp K n d := ∏ e, MvPolynomial.X e
variable {A : Type} [CommRing A] [Algebra K A] (C : ChartRings K A n d)
end GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaUnique


