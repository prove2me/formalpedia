-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LsRho.mapH_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:14.147798+00:00
-- url     : https://prove2.me/submissions/88ec73b7-8d42-4c3f-8b42-66603f164398

import Mathlib
import Definitions.hex_58.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoDMk
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LsRho
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.LsRho
theorem _root_.solution {K : Cx.{1} W} (φ : Cx.Hom K K (RingHom.id W)) (n : ℕ)
    (h : ∀ x, φ.f n x = x) (u : K.H n) : φ.mapH n u = u := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact congrArg Submodule.Quotient.mk (Subtype.ext (h z.1))
end GlobalTheory.CompanionTheory.LsRho
