-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.sum_pi_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:42:47.462122+00:00
-- url     : https://prove2.me/submissions/45b44d46-6948-4849-80da-629e853bb0e0

import Mathlib
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Theorems.hex_b1.hex_a8.Thm_DiscreteGroups_sglob_DzFe_sum_psi_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (ψ₀ : AddChar (ZMod g) Circle) (hψ : ψ₀ ≠ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ZMod g) :
    ∑ f : ι → ZMod g, (ψ₀ (∑ i, f i * c i) : ℂ) = if c = 0 then (g : ℂ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ f : ι → ZMod g, (ψ₀ (∑ i, f i * c i) : ℂ) = ∏ i, (ψ₀ (f i * c i) : ℂ) := fun f => by
    have hs : ∀ s : Finset ι, psiC ψ₀ (∑ i ∈ s, f i * c i) = ∏ i ∈ s, psiC ψ₀ (f i * c i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]
    exact hs Finset.univ
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i t => (ψ₀ (t * c i) : ℂ))]
  simp_rw [sum_psi_mul ψ₀ hψ]
  split_ifs with hc
  · subst hc
    simp
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
end DiscreteGroups.sglob.DzFe
