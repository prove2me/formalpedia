-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.lo_sle
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:26:06.076958+00:00
-- url     : https://prove2.me/submissions/f05a2696-b240-454a-b2f3-1af0c54c587a

import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain

section
variable {m : ℕ}

theorem aux_mem {S : Finset (Fin m → SignType)} (h : S.Nonempty) : lo S ∈ S := by
  unfold GlobalTheory.CompanionTheory.SignChain.lo
  rw [dif_pos h]
  exact (S.exists_min_image _ h).choose_spec.1

theorem aux_min {S : Finset (Fin m → SignType)} (h : S.Nonempty) {x} (hx : x ∈ S) : rk (lo S) ≤ rk x := by
  unfold GlobalTheory.CompanionTheory.SignChain.lo
  rw [dif_pos h]
  exact (S.exists_min_image _ h).choose_spec.2 x hx

theorem aux_sle {S : Finset (Fin m → SignType)} (h : S.Nonempty)
    (hc : IsChain SLe (↑S : Set (Fin m → SignType))) {x} (hx : x ∈ S) : SLe (lo S) x := by
  by_cases e : lo S = x
  · rw [e]; intro i _; rfl
  rcases hc (aux_mem h) hx e with h1 | h1
  · exact h1
  have sub : (Finset.univ.filter fun j => x j ≠ 0) ⊆ (Finset.univ.filter fun j => lo S j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [h1 j hj]; exact hj
  have eq := Finset.eq_of_subset_of_card_le sub (aux_min h hx)
  intro i hi
  have : i ∈ (Finset.univ.filter fun j => x j ≠ 0) := by
    rw [eq]; simpa using hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact (h1 i this).symm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
theorem _root_.solution {S : Finset (Fin m → SignType)} (h : S.Nonempty)
    (hc : IsChain SLe (↑S : Set (Fin m → SignType))) {x} (hx : x ∈ S) : SLe (lo S) x  := by
  exact aux_sle h hc hx

