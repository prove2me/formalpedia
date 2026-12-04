-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.serre_tot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:11.557621+00:00
-- url     : https://prove2.me/submissions/51631c41-23be-44f2-9505-899a8382e03e

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_c3.hex_65.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_of_surjective
import Theorems.hex_94.hex_37.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_Ff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (𝒮 : Serre.{w} R) (K : DCx.{w} R) (n : ℕ)
    (h : ∀ p q, p + q = n → 𝒮.P ((colH K q).H p)) : 𝒮.P (K.tot.H n) := by
  refine serre_of_surjective 𝒮 (Ff K n 0).subtype ?_ (serre_Ff 𝒮 K n h (n + 1) 0 (by omega))
  intro x
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨⟨_, ⟨z, fun p q hp => absurd hp (Nat.not_lt_zero p)⟩, rfl⟩, rfl⟩
end GlobalTheory.CompanionTheory.CechSerre
