-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.tg_spec_neg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:26:06.56948+00:00
-- url     : https://prove2.me/submissions/28f6367d-bc25-4ff8-bc5c-2584c0e2eafa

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
theorem _root_.solution {ε : SignType} (hε : ε ≠ 0) {i : Fin m} {c : Finset (Fin m → SignType)}
    (hc : IsChain SLe (↑c : Set (Fin m → SignType))) (hN : (c.filter fun e => e i = -ε).Nonempty) :
    ∃ e ∈ c, e i = -ε ∧ tg ε i c = Function.update e i 0 ∧
      ∀ x ∈ c, SLe (tg ε i c) x ∨ SLe x (tg ε i c)  := by
  set F := c.filter fun e => e i = -ε with hF
  set e := lo F with he
  have heF : e ∈ F := aux_mem hN
  have hec : e ∈ c := (Finset.mem_filter.mp heF).1
  have hei : e i = -ε := (Finset.mem_filter.mp heF).2
  have hne : -ε ≠ 0 := by
    intro h; apply hε
    revert h; cases ε <;> decide
  have htg : tg ε i c = Function.update e i 0 := by
    unfold GlobalTheory.CompanionTheory.SignChain.tg
    rw [if_pos hN]
  refine ⟨e, hec, hei, htg, fun x hx => ?_⟩
  rw [htg]
  by_cases hxi : x i = -ε
  · left
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, hxi⟩
    have hcF : IsChain SLe (↑F : Set (Fin m → SignType)) :=
      hc.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have h1 := aux_sle hN hcF hxF
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [Function.update_self] at hj; exact absurd rfl hj
    · rw [Function.update_of_ne hji] at hj ⊢
      exact h1 j hj
  · right
    have hxe : SLe x e := by
      have ne : x ≠ e := fun h => hxi (h ▸ hei)
      rcases hc hx hec ne with h1 | h1
      · exact h1
      · exact absurd ((h1 i (hei ▸ hne)).trans hei) hxi
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact absurd ((hxe j hj).symm.trans hei) hxi
    · rw [Function.update_of_ne hji]; exact hxe j hj

