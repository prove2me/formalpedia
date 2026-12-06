-- Prove2me | solution 2 for GlobalTheory.T.tensor_noetherian_affine_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:06.34373+00:00
-- url     : https://prove2.me/submissions/bfa37d61-38ee-4e76-8852-cd28d9a22c43

import Mathlib
import Definitions.hex_67.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorNoetherianAffineOpen
import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_76.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorNoetherianAffineOpenStatement
import Theorems.hex_14.hex_d2.Thm_GlobalTheory_CompanionTheory_GE_krull_noeth_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) {Z : Scheme.{0}} (ψ : Z ⟶ J.subscheme), IsProper ψ → ∀ (V : X.Opens), IsAffineOpen V → ∀ (U : Z.Opens), IsAffineOpen U → ∀ h : U ≤ (ψ ≫ J.subschemeι) ⁻¹ᵁ V, letI : Algebra Γ(X, V) Γ(Z, U) := ((ψ ≫ J.subschemeι).appLE V U h).hom.toAlgebra; ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra Γ(X, V) R], IsNoetherianRing (R ⊗[Γ(X, V)] Γ(Z, U)) := by
  first | exact @GlobalTheory.CompanionTheory.GE.krull_noeth_chart | exact GlobalTheory.CompanionTheory.GE.krull_noeth_chart | (intros; apply GlobalTheory.CompanionTheory.GE.krull_noeth_chart <;> assumption)
end _root_.GlobalTheory.T
