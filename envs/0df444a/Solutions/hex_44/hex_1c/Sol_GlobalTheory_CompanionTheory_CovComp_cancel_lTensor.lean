-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CovComp.cancel_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:11.045635+00:00
-- url     : https://prove2.me/submissions/2ee8296b-c2bf-4001-bf23-64c78e7c3942

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_f8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodBaseChange
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProductStatement
import Definitions.hex_ee.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CancelLTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CovComp
namespace GlobalTheory.CompanionTheory.CovComp
theorem _root_.solution (A : Type) [CommRing A] (B : Type) [CommRing B] [Algebra A B]
    (B₁ : Type) [CommRing B₁] [Algebra A B₁] [Algebra B B₁] [IsScalarTower A B B₁]
    {K₁ K₀ : Type} [AddCommGroup K₁] [Module A K₁] [AddCommGroup K₀] [Module A K₀]
    (d : K₁ →ₗ[A] K₀) (w : B₁ ⊗[B] (B ⊗[A] K₁)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B B₁ B₁ K₀ ((d.baseChange B).lTensor B₁ w) =
      d.lTensor B₁ (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B₁ B₁ K₁ w) := by
  induction w with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b t =>
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul c k => simp [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.smul_tmul']
end GlobalTheory.CompanionTheory.CovComp
