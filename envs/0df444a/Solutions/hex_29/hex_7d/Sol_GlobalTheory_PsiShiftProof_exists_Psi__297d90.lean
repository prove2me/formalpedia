-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.exists_Psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:20.066267+00:00
-- url     : https://prove2.me/submissions/ff410902-aaf6-442a-92d8-d09fa3dc6b44

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_be.hex_32.Thm_GlobalTheory_PsiShiftProof_exists_pull_basis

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
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V]
omit [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution [FiniteDimensional k⸨X⸩ V] {σ : k⸨X⸩ →ₐ[k] k⸨X⸩} {f : V →ₗ[k] V} (hf : Semi σ f)
    (ht : Submodule.span k⸨X⸩ (Set.range f) = ⊤) (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) (hψ : ∀ a x, ψ (σ a * x) = a * ψ x) :
    ∃ Ψ : V →ₗ[k] V, ∀ (a : k⸨X⸩) (x : V), Ψ (a • f x) = ψ a • x := by
  let b := Module.finBasis k⸨X⸩ V
  obtain ⟨c, hc⟩ := exists_pull_basis hf ht b
  refine ⟨⟨⟨fun x => ∑ i, ψ (c.repr x i) • b i, fun x y => ?_⟩, fun r x => ?_⟩, fun a x => ?_⟩
  · simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_one_smul k⸨X⸩ r x, map_smul, Finsupp.smul_apply, smul_assoc, one_smul, map_smul, smul_assoc]
  · change ∑ i, ψ (c.repr (a • f x) i) • b i = _
    have h1 : a • f x = ∑ i, (σ (b.repr x i) * a) • c i := by
      conv_lhs => rw [← b.sum_repr x, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hf, hc, smul_smul, mul_comm]
    conv_rhs => rw [← b.sum_repr x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, c.repr_sum_self, hψ, smul_smul, mul_comm]
end GlobalTheory.PsiShiftProof
