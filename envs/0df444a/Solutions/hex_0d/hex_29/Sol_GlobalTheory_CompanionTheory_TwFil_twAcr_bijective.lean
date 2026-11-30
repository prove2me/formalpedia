-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.twAcr_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:04:16.69519+00:00
-- url     : https://prove2.me/submissions/005aa7d7-f0e2-4914-9206-7449e1b9fd75

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_9f.hex_99.Thm_GlobalTheory_CompanionTheory_TwFil_pdOk_twBack
import Theorems.hex_9f.hex_88.Thm_GlobalTheory_CompanionTheory_TwFil_acr_eq_self
import Theorems.hex_6d.hex_95.Thm_GlobalTheory_CompanionTheory_TwFil_pdOk_self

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
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.TwFil
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (n : ℕ) : Function.Bijective (twAcr σ A n) := by
  have e1 : (twBack σ A).comp (twId σ A) = RingHom.id (tw σ A).A := RingHom.ext fun _ => rfl
  have e2 : (twId σ A).comp (twBack σ A) = RingHom.id A.A := RingHom.ext fun _ => rfl
  have h1 : PdOk ((twBack σ A).comp (twId σ A)) := e1 ▸ pdOk_self (tw σ A)
  have h2 : PdOk ((twId σ A).comp (twBack σ A)) := e2 ▸ pdOk_self A
  refine Function.bijective_iff_has_inverse.2 ⟨(pdOk_twBack σ A).acr n, fun x => ?_, fun x => ?_⟩
  · exact (PdOk.acr_comp (pdOk_twId σ A) (pdOk_twBack σ A) h1 n x).symm.trans (acr_eq_self h1 e1 n x)
  · exact (PdOk.acr_comp (pdOk_twBack σ A) (pdOk_twId σ A) h2 n x).symm.trans (acr_eq_self h2 e2 n x)
end GlobalTheory.CompanionTheory.TwFil
