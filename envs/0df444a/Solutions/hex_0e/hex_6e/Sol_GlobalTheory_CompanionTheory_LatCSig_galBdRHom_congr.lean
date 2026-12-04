-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCSig.galBdRHom_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:23:39.821017+00:00
-- url     : https://prove2.me/submissions/f86e949f-f4fe-4dad-9917-d75308b93e3e

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_9d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLamGaloisEquivariant
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_CompanionTheory_LatCSig_galQuot_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCSig
variable {p : ℕ} [Fact p.Prime] {K K' : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GlobalTheory.CompanionTheory.LatCSig
theorem _root_.solution (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (τ : PadicAlgCl p ≃ₐ[K'] PadicAlgCl p)
    (h : ∀ y, σ y = τ y) : galBdRHom σ = galBdRHom τ :=
  RingHom.ext fun x => IsPerfectoidField.evalB_ext fun n => by
    rw [evalB_galBdRHom, evalB_galBdRHom, galQuot_congr σ τ h]
end GlobalTheory.CompanionTheory.LatCSig
