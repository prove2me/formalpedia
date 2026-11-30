-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.diffAbs_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:58.518294+00:00
-- url     : https://prove2.me/submissions/b11b213f-0169-4966-a581-14aa59146ca2

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_a5.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_diffAbs_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (v : Valuation K NNReal) (σ : E →+* K) {δ : 𝓞 E}
    (h : differentIdeal ℤ (𝓞 E) = Ideal.span {δ}) : diffAbs v σ = v (σ (δ : E)) := by
  refine le_antisymm (ciSup_le fun x => ?_)
    ((diffAbs_bounds v σ).2.2 δ (h ▸ Ideal.mem_span_singleton_self δ))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (h.le x.2)
  have hi : IsIntegral ℤ (σ (y : E)) := y.isIntegral_coe.map σ.toIntAlgHom
  have hi' : IsIntegral v.integer (σ (y : E)) := hi.tower_top
  have h1 : v (σ (y : E)) ≤ 1 := (Valuation.integer.integers v).mem_of_integral hi'
  rw [← hy, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul]
  exact mul_le_of_le_one_left' h1
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
