-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.exists_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:08.985173+00:00
-- url     : https://prove2.me/submissions/50894cbb-dbaf-4727-989f-6c658c66c05a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_75.hex_9d.Thm_GlobalTheory_finrank_tensorProduct_eq_finrank_fiber


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (K : Type) [Field K] [Algebra R K] :
    ∃ f : R, algebraMap R K f ≠ 0 ∧ ∀ (L : Type) [Field L] [Algebra R L], algebraMap R L f ≠ 0 →
      finrank L (L ⊗[R] M) ≤ finrank K (K ⊗[R] M) := by
  let q : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩
  obtain ⟨_, ⟨f, rfl⟩, hpf, hf⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff).1
    (Semicont.eventually_finrank_fiber_le (M := M) q)
  refine ⟨f, hpf, fun L _ _ hL => ?_⟩
  let q' : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R L), RingHom.ker_isPrime _⟩
  rw [finrank_tensorProduct_eq_finrank_fiber L q' rfl, finrank_tensorProduct_eq_finrank_fiber K q rfl]
  exact hf (show q' ∈ _ from hL)
end GlobalTheory.ZM.FormsFamily
