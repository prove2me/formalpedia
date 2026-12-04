-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.exists_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:30:11.230301+00:00
-- url     : https://prove2.me/submissions/fffa5ec8-6741-4718-8c18-ee21e541123a

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (xa : PadicAlgCl l) (hx : ‖xa‖ ≤ 1) :
    ∃ E₀ : ℤ_[l][X], aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) = 0 ∧
      aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))).derivative ≠ 0 := by
  have hi : IsIntegral ℚ_[l] xa := Algebra.IsIntegral.isIntegral xa
  have h := hx
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralValue_le_one_iff (minpoly.monic hi)] at h
  have hl : minpoly ℚ_[l] xa ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := l)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨E₀, hE⟩ := (Polynomial.mem_lifts _).1 hl
  refine ⟨E₀, ?_, ?_⟩
  · rw [hE]; exact minpoly.aeval _ _
  · rw [hE]
    exact Polynomial.Separable.aeval_derivative_ne_zero (minpoly.irreducible hi).separable
      (minpoly.aeval _ _)
end GlobalTheory.CompanionTheory.LatOKElem
