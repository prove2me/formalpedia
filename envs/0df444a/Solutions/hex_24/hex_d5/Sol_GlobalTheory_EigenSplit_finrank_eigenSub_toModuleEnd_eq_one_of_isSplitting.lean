-- Prove2me | solution 1 for GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one_of_isSplitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:18.215628+00:00
-- url     : https://prove2.me/submissions/94611ada-4a47-45ac-809e-f4854262f581

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
import Theorems.hex_0c.hex_86.Thm_GlobalTheory_EigenSplit_idem_ne_zero
import Theorems.hex_49.hex_00.Thm_GlobalTheory_EigenSplit_eigenSub_toModuleEnd_eq_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory
open GlobalTheory.EigenSplit
namespace GlobalTheory.EigenSplit
theorem _root_.solution {E V : Type} [Field E] [NumberField E]
    [CommRing V] [IsDomain V] [ValuationRing V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → 𝓞 E →+* V) (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
    (h : IsSplitting fun i => (algebraMap V K).comp (σ i)) (i₀ : ι) :
    Module.finrank V (eigenSub (baseChangeAction V
      (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E))) (σ i₀)) = 1 := by
  have : FaithfulSMul V K :=
    (faithfulSMul_iff_algebraMap_injective V K).2 (IsFractionRing.injective V K)
  have : Module.Flat V K := flat_of_valuationRing V K
  rw [← finrank_eigenSub_of_flat (R' := K) (extendTensor_equivariant V K _)
    (isBaseChange_extendTensor ℤ V K (𝓞 E)) (σ i₀)]
  have hs := eigenSub_toModuleEnd_eq_span h i₀
  beta_reduce at hs
  rw [hs]
  exact finrank_span_singleton (idem_ne_zero h i₀)
end GlobalTheory.EigenSplit
