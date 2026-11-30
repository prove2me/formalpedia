-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLog_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:55:36.37947+00:00
-- url     : https://prove2.me/submissions/98533eed-56b0-4593-a072-de680dfcc075

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_grLog_diag
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (p : ℕ) [Fact p.Prime] {n : ℕ} (i : Fin n) :
    grLog (Valued.v : Valuation ℂ_[p] NNReal)
      (Submodule.span 𝓞_ℂ_[p] (Set.range fun j => (p : ℂ_[p]) • Pi.basisFun ℂ_[p] (Fin n) j))
      (Pi.basisFun ℂ_[p] (Fin n)) i = Real.log p := by
  have hp : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [grLog_diag (PadicComplexInt.integers p) _ (fun _ => (p : ℂ_[p])) i hp,
    PadicComplex.valuation_p]
  simp
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
