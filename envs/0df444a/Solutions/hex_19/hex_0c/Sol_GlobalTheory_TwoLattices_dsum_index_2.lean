-- Prove2me | solution 2 for GlobalTheory.TwoLattices.dsum_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:52.194969+00:00
-- url     : https://prove2.me/submissions/b4463a3e-cb0d-4cb3-8754-b5275b30392d

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_ad.hex_f6.Thm_GlobalTheory_TwoLattices_dsum_refine
import Theorems.hex_7b.hex_0e.Thm_GlobalTheory_TwoLattices_dsum_mul
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
namespace GlobalTheory.TwoLattices
theorem _root_.solution {Γ H H' : Subgroup G} (hle : H' ≤ H) (hne : H'.relIndex H ≠ 0) (hc : Cover Γ H') {Φ : G → ℂ}
    (hl : ∀ (γ : Γ) g, Φ ((γ : G) * g) = Φ g) (hr : ∀ κ ∈ H, ∀ g, Φ (g * κ) = Φ g) :
    dsum Γ H' Φ = (H'.relIndex H : ℂ) * dsum Γ H Φ := by
  obtain ⟨F, h1, h2, h3⟩ := exists_cosetReps hle hne
  rw [dsum_refine hle hc hl (fun κ hκ => hr κ (hle hκ)) h1 h2, ← dsum_mul]
  congr 1
  funext g
  rw [Finset.sum_congr rfl fun u hu => hr u (h1 u hu) g, Finset.sum_const, h3, nsmul_eq_mul]
end GlobalTheory.TwoLattices
