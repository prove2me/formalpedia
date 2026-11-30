-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:41:26.963928+00:00
-- url     : https://prove2.me/submissions/8a7ba3d8-e035-4202-8c25-e7ab1b4a6289

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_PsiShiftProof_range_iff
import Theorems.hex_b2.hex_e2.Thm_GlobalTheory_PsiShiftProof_psi_del


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution : ∃ ψ : k⸨X⸩ →ₗ[k] k⸨X⸩, ∀ x, ι (ψ x) = psiPi k l (ι x) := by
  have : ∀ x, ∃ y, ι y = psiPi k l (ι x) := fun x => (range_iff hι _).2 fun t ht => by
    rw [← psi_del, (range_iff hι _).1 ⟨x, rfl⟩ t ht]
  choose ψ hψ using this
  refine ⟨⟨⟨ψ, fun x y => ι.injective ?_⟩, fun c x => ι.injective ?_⟩, hψ⟩
  · change ι _ = ι _
    simp only [map_add, hψ]
  · change lin ι (ψ (c • x)) = lin ι (c • ψ x)
    rw [map_smul, lin_apply, lin_apply, hψ, hψ, ← map_smul, ← lin_apply ι, map_smul, lin_apply]
end GlobalTheory.PsiShiftProof
