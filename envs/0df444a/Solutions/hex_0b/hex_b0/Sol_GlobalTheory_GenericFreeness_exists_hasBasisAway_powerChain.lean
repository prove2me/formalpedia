-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.exists_hasBasisAway_powerChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:44:28.01094+00:00
-- url     : https://prove2.me/submissions/f1b38e52-5b3f-4790-a90f-d8993a4e8652

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_GenericFreeness_HasBasisAway_of_dvd
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_9f.hex_3c.Thm_GlobalTheory_GenericFreeness_powerChain_mono
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_GenericFreeness_map_powerChain_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
namespace GlobalTheory.GenericFreeness
theorem _root_.solution [IsDomain R] (t : Module.End T M) (N : Submodule T M)
    [IsNoetherian T N]
    (H : ∀ K : Submodule T N, ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R (N ⧸ K)) ⊤) :
    ∃ a : R, a ≠ 0 ∧
      HasBasisAway a (N.restrictScalars R) (⨆ d, (powerChain t N d).restrictScalars R) := by
  let K : ℕ → Submodule T N := fun d => (powerChain t N d).comap ((t ^ (d + 1)) ∘ₗ N.subtype)
  have hK : Monotone K := monotone_nat_of_le_succ fun d x hx => by
    have := map_powerChain_le t N d (mem_map_of_mem hx)
    simpa [K, pow_succ' t (d + 1)] using this
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨K, hK⟩
  choose a ha0 ha using H
  refine ⟨∏ i ∈ Finset.range (n + 1), a (K i), Finset.prod_ne_zero_iff.2 fun i _ => ha0 _, ?_⟩
  refine HasBasisAway.iSup (fun d => (powerChain t N d).restrictScalars R)
    (fun i j hij => powerChain_mono t N hij) fun d => ?_
  have hdvd : a (K d) ∣ ∏ i ∈ Finset.range (n + 1), a (K i) := by
    rcases le_total d n with h | h
    · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    · have : K n = K d := hn d h
      rw [← this]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self n))
  have h1 := ((ha (K d)).of_dvd hdvd).comap ((K d).mkQ.restrictScalars R)
    (K d).mkQ_surjective
  have e1 : LinearMap.ker ((K d).mkQ.restrictScalars R) =
      ((powerChain t N d).restrictScalars R).comap
        (((t ^ (d + 1)) ∘ₗ N.subtype).restrictScalars R) := by
    ext x
    exact Quotient.mk_eq_zero (K d)
  rw [e1] at h1
  have h2 := HasBasisAway.map _ _ h1
  have e2 : LinearMap.range (((t ^ (d + 1)) ∘ₗ N.subtype).restrictScalars R) =
      (N.map (t ^ (d + 1))).restrictScalars R := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨y, y.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩⟩
  rw [e2, ← restrictScalars_sup] at h2
  exact h2
end GlobalTheory.GenericFreeness
