-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.monomial_mem_exceptional_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:52:25.879027+00:00
-- url     : https://prove2.me/submissions/012239e2-aca8-4907-a13f-e2aaa62169c8

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Theorems.hex_c8.hex_e9.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_sub_oneE_mem_cone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (g : Gam n d)
    (hg : g ∈ (cone S : AddSubmonoid (Gam n d))) (ht : 1 ≤ tdeg g) : mon K g hg ∈ I0 n K S := by
  have hex : ∃ k, (S = ∅ ∨ k ∈ S) ∧ (k ∈ S ∨ 1 ≤ g (Sum.inr k)) := by
    by_cases hS : S = ∅
    · by_contra hno
      push_neg at hno
      have hsum : ∑ j, g (Sum.inr j) ≤ 0 := Finset.sum_nonpos fun j _ => by
        have := (hno j (Or.inl hS)).2
        omega
      have ht' : 1 ≤ ∑ j, g (Sum.inr j) := ht
      omega
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hS
      exact ⟨k, Or.inr hk, Or.inl hk⟩
  obtain ⟨k, hkS, hk⟩ := hex
  have h' := sub_oneE_mem_cone hg ht k hk
  have hmul : mon K g hg =
      mon K (oneE (Sum.inr k)) (oneE_mem S _) * mon K (g - oneE (Sum.inr k)) h' := by
    simp only [mon, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    ext1
    simp
  rw [hmul]
  unfold I0
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, hkS, rfl⟩)
end GlobalTheory.CompanionTheory.SurjectionOntoH4
