-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.eta_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:21:25.327272+00:00
-- url     : https://prove2.me/submissions/80f5bc18-277f-49d4-950b-45efbe491935

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_f9.hex_80.Thm_GlobalTheory_CompanionTheory_RelKill_wedge_mul
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2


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
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution (hFL : FormLaws) {a : ℕ} (u : Aˣ) (f f' : A) (huf : f = u * f')
    (hnz : ∀ ω : Om K A (a + 1), f • ω = 0 → ω = 0) (w w' wu : Om K A a →ₗ[A] Om K A (a + 1))
    (hw : ∀ g₀ (g : Fin a → A), w (form K g₀ g) = form K g₀ (Fin.cons f g))
    (hw' : ∀ g₀ (g : Fin a → A), w' (form K g₀ g) = form K g₀ (Fin.cons f' g))
    (hwu : ∀ g₀ (g : Fin a → A), wu (form K g₀ g) = form K g₀ (Fin.cons (u : A) g)) (ω : Om K A a)
    (η η' : Om K A (a + 1)) (hη : f • η = w ω) (hη' : f' • η' = w' ω) :
    η - η' = (↑u⁻¹ : A) • wu ω := by
  subst huf
  have e := wedge_mul hFL (u : A) f' w w' wu hw hw' hwu ω
  have : ((u : A) * f') • (η - η' - (↑u⁻¹ : A) • wu ω) = 0 := by
    have e2 : ((u : A) * f') • ((↑u⁻¹ : A) • wu ω) = f' • wu ω := by
      rw [smul_smul, mul_comm (u : A), mul_assoc, Units.mul_inv, mul_one]
    rw [smul_sub, smul_sub, hη, e, e2, ← hη', smul_smul]
    abel
  exact sub_eq_zero.1 (hnz _ this)
end GlobalTheory.CompanionTheory.RelKill
