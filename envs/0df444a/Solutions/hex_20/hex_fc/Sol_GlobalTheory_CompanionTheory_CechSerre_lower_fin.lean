-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.lower_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:07:57.086192+00:00
-- url     : https://prove2.me/submissions/e9095215-e8d9-473a-a292-11ea05fbd652

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence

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
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (x : ∀ p q, K.X p q) (hT : x ∈ K.T n) {a q : ℕ} (haq : a + q = n) (h0 : ∀ p q, p < a → x p q = 0)
    (W : ∀ p q, K.X p q) (hW : ∀ p r, p < a + 1 → K.D W p r = K.sgl a q (x a q) p r) :
    ∀ p r, p < a + 1 → (x - K.D W) p r = 0 := by
  intro p r hp
  rw [Pi.sub_apply, Pi.sub_apply, hW p r hp]
  by_cases h : p = a ∧ r = q
  · obtain ⟨rfl, rfl⟩ := h
    rw [K.sgl_self, sub_self]
  · rw [K.sgl_ne _ (by omega), sub_zero]
    by_cases hpa : p < a
    · exact h0 p r hpa
    · exact hT p r (by omega)
end GlobalTheory.CompanionTheory.CechSerre
