-- Prove2me | Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:08:08.510752+00:00
-- url     : https://prove2.me/theorems/daacd5ac-1be7-5db7-9185-ac7d7baa4120
-- title:
--   Teichmuller Nu Frobenius Compat
-- statement:
--   Definitions and structural lemmas for Teichmuller Nu Frobenius Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TeichmullerNuFrobeniusCompat.lean

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.NuPhi
variable {l : ℕ} [Fact l.Prime]
instance tripleL (N : ℕ) : RingHomCompTriple (ACris.phi ℂ_[l] l) (Mid.phiA l N) (Mid.phiA l (N + 1)) :=
  ⟨by
    have e : Mid.phiA l (N + 1) = Mid.phiA l N * ACris.phi ℂ_[l] l := pow_succ _ _
    rw [e]; rfl⟩
instance tripleR (N : ℕ) : RingHomCompTriple (Mid.phiA l N) (ACris.phi ℂ_[l] l) (Mid.phiA l (N + 1)) :=
  ⟨by
    have e : Mid.phiA l (N + 1) = ACris.phi ℂ_[l] l * Mid.phiA l N := pow_succ' _ _
    rw [e]; rfl⟩
end GlobalTheory.CompanionTheory.NuPhi


