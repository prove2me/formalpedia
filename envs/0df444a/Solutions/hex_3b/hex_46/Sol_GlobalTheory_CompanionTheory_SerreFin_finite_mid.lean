-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SerreFin.finite_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:49.895925+00:00
-- url     : https://prove2.me/submissions/16109f08-faa4-4908-83f0-3ac7ff5c185d

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_25.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SerreFin
namespace GlobalTheory.CompanionTheory.SerreFin
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (h : Function.Exact f g)
    [Module.Finite R M₁] [Module.Finite R M₃] : Module.Finite R M₂ := by
  have hk : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.1 h
  haveI : Module.Finite R (LinearMap.ker g) := by
    rw [hk]
    exact Module.Finite.range f
  haveI : IsNoetherian R M₃ := isNoetherian_of_isNoetherianRing_of_finite R M₃
  haveI : Module.Finite R (M₂ ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
end GlobalTheory.CompanionTheory.SerreFin
