-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrpMain.Res.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:53.037138+00:00
-- url     : https://prove2.me/submissions/6fadb595-fd88-4170-8325-7274fbb9437b

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_6f.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCochainCoordinateExtension
import Definitions.hex_59.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCochainFiltrationDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrpMain
variable {R : Type} [CommRing R] {G : Type} [TopologicalSpace G] [AddCommGroup G]
  {M : Type w} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.GrpMain
namespace Res
theorem _root_.solution (ρ : Multiplicative G →* (M →ₗ[R] M)) {S S' : Set G} (D : Submodule R M) (t : R)
    (h : ∀ n, eqv ρ S n = eqv ρ S' n) (hr : Res ρ S D t) : Res ρ S' D t := by
  have e : eqv ρ S = eqv ρ S' := funext h
  unfold Res at hr ⊢
  rw [← e]
  exact hr
end Res
end GlobalTheory.CompanionTheory.GrpMain
