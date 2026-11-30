-- Prove2me | solution 1 for GlobalTheory.RingAsStable.stable_adicHull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:05.603057+00:00
-- url     : https://prove2.me/submissions/b5b5b152-ba9e-4ccd-bfc7-64b04d1e0e1a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_0f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStable
import Theorems.hex_27.hex_3a.Thm_GlobalTheory_RingAsStable_mem_adicHull
import Theorems.hex_b6.hex_e1.Thm_GlobalTheory_RingAsStable_le_adicHull
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_RingAsStable_mem_adicHull_of_approx
import Theorems.hex_14.hex_aa.Thm_GlobalTheory_RingAsStable_stable_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingAsStable
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {R : Type} [CommRing R]
namespace GlobalTheory.RingAsStable
theorem _root_.solution [IsDomain R] (S : Set R) (π : R) (hπ0 : π ≠ 0) (σ : R →+* R)
    (hS : ∀ w ∈ S, σ w = w) (u : R) (hu : u ∈ adicHull (Subring.closure (insert π S)) π)
    (hσ : σ π = π * u) (a : R) (ha : a ∈ adicHull (Subring.closure (insert π S)) π) :
    σ a ∈ adicHull (Subring.closure (insert π S)) π ∧
      ∃ b ∈ adicHull (Subring.closure (insert π S)) π, σ a - a = π * b := by
  have H := stable_closure S π _ (le_adicHull _ π) σ hS u hu hσ
  have approx : ∀ m : ℕ, ∃ b ∈ adicHull (Subring.closure (insert π S)) π,
      ∃ r, σ a - a = π * (b + π ^ m * r) := by
    intro m
    obtain ⟨p, hp, r, hr⟩ := mem_adicHull.1 ha (m + 1)
    obtain ⟨-, b, hb, h⟩ := H p hp
    have h2 := congrArg σ hr
    rw [map_sub, map_mul, map_pow, hσ, mul_pow] at h2
    exact ⟨b, hb, r - u ^ (m + 1) * σ r, by linear_combination h - h2 + hr⟩
  obtain ⟨b0, -, r0, h0⟩ := approx 0
  have hb : b0 + π ^ 0 * r0 ∈ adicHull (Subring.closure (insert π S)) π := by
    refine mem_adicHull_of_approx fun m => ?_
    obtain ⟨b, hb, r, h⟩ := approx m
    refine ⟨b, hb, -r, ?_⟩
    have := mul_left_cancel₀ hπ0 (h0.symm.trans h)
    linear_combination -this
  refine ⟨?_, _, hb, h0⟩
  have : σ a = a + π * (b0 + π ^ 0 * r0) := by linear_combination h0
  rw [this]
  exact Subring.add_mem _ ha (Subring.mul_mem _
    (le_adicHull _ π (Subring.subset_closure (Set.mem_insert _ _))) hb)
end GlobalTheory.RingAsStable
