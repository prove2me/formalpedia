-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.krull_noeth_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:44.982559+00:00
-- url     : https://prove2.me/submissions/e20cd8af-3205-4c15-85e6-d7ee99fdb7ad

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_67.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorNoetherianAffineOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) {Z : Scheme.{0}} (ψ : Z ⟶ J.subscheme), IsProper ψ → ∀ (V : X.Opens), IsAffineOpen V → ∀ (U : Z.Opens), IsAffineOpen U → ∀ h : U ≤ (ψ ≫ J.subschemeι) ⁻¹ᵁ V, letI : Algebra Γ(X, V) Γ(Z, U) := ((ψ ≫ J.subschemeι).appLE V U h).hom.toAlgebra; ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra Γ(X, V) R], IsNoetherianRing (R ⊗[Γ(X, V)] Γ(Z, U)) := by
  intro X J Z ψ hψ V hV U hU h
  have hft : ((ψ ≫ J.subschemeι).appLE V U h).hom.FiniteType := by
    haveI : LocallyOfFiniteType ψ := inferInstance
    haveI : LocallyOfFiniteType (ψ ≫ J.subschemeι) := inferInstance
    exact LocallyOfFiniteType.finiteType_appLE (ψ ≫ J.subschemeι) hV hU h
  letI : Algebra Γ(X, V) Γ(Z, U) := ((ψ ≫ J.subschemeι).appLE V U h).hom.toAlgebra
  intro R _ _ _
  haveI : Algebra.FiniteType Γ(X, V) Γ(Z, U) := by
    exact hft
  haveI : Algebra.FiniteType R (R ⊗[Γ(X, V)] Γ(Z, U)) := inferInstance
  exact Algebra.FiniteType.isNoetherianRing R _
end GlobalTheory.CompanionTheory.GE
