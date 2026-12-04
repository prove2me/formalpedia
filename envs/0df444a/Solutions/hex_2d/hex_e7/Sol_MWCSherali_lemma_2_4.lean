-- Prove2me | solution 1 for MWCSherali.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:03:27.009653+00:00
-- url     : https://prove2.me/submissions/7d4f7b6b-f067-44ae-9338-bc6b127ab273

import Mathlib
import Definitions.hex_d8.hex_e4.Def_MWCSherali_Grid
import Definitions.hex_9c.hex_24.Def_MWCSherali_edges
import Definitions.hex_d2.hex_ea.Def_MWCSherali_OPTno
import Definitions.hex_f9.hex_b8.Def_MWCSherali_LPvertex

open MWCSherali

theorem mwc_lemma_2_4_sup (k n : ℕ) (x y : Grid k n) (i j : Fin k) (hij : i ≠ j)
    (h : x.1 + Pi.single j 1 = y.1 + Pi.single i 1) :
    x.1 ⊔ y.1 = x.1 + Pi.single j 1 := by
  funext t
  have ht := congrFun h t
  simp only [Pi.add_apply, Pi.single_apply, Pi.sup_apply] at ht ⊢
  split_ifs at ht ⊢ <;> subst_vars <;> simp_all; omega

theorem solution (k n : ℕ) (hn : 0 < n) (w : Sym2 (MWCSherali.Grid k n) → ℝ)
    (hw : ∀ e ∈ MWCSherali.edges k n, 0 ≤ w e) :
    MWCSherali.LPvertex w ≤ MWCSherali.OPTno w := by
  classical
  have hL : ∀ x : Grid k n, (Lno x).Nonempty := by
    intro x
    unfold Lno
    split_ifs with hx
    · obtain ⟨i, hi⟩ := hx
      exact ⟨i.castSucc, Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩⟩
    · exact ⟨Fin.last k, by simp⟩
  have : Nonempty {P : Grid k n → Fin (k + 1) // IsNonOppCut P} :=
    ⟨⟨fun x => (hL x).choose, fun x => (hL x).choose_spec⟩⟩
  apply le_ciInf
  rintro ⟨P, hP⟩
  let σ : (V : Grid k (n + 1)) → Omega V := fun V =>
    ⟨fun u => if u ∈ cell V then P u else Fin.last k,
      fun u => ⟨fun h => by simp [h, hP u], fun h => by simp [h]⟩⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨μ, lam, hμ, -, -, rfl⟩
    apply Finset.sum_nonneg
    intro e he
    apply mul_nonneg (hw e he)
    induction e using Sym2.ind with
    | h x y =>
      simp only [Sym2.lift_mk]
      apply Finset.sum_nonneg
      intro V _
      split_ifs
      · apply Finset.sum_nonneg
        intro τ _
        split_ifs
        · exact hμ V τ
        · exact le_rfl
      · exact le_rfl
  · refine ⟨fun V τ => if τ = σ V then 1 else 0, fun u a => if P u = a then 1 else 0,
      ?_, ?_, ?_, ?_⟩
    · intro V τ
      dsimp only
      split_ifs <;> norm_num
    · intro V
      simp
    · intro V u hu a _
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single (σ V)]
      · simp only [if_true]
        simp [σ, hu]
      · intro τ _ hτ
        simp [hτ]
      · simp
    · unfold cost
      apply Finset.sum_congr rfl
      intro e he
      have he' := he
      simp only [edges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      obtain ⟨⟨x, y⟩, ⟨i, j, hij, h⟩, rfl⟩ := he'
      have hsup := mwc_lemma_2_4_sup k n x y i j hij h
      have hs : ∑ t, (x.1 + (Pi.single j 1 : Fin k → ℕ)) t = n + 1 := by
        simp [Finset.sum_add_distrib, x.2]
      let V0 : Grid k (n + 1) := ⟨x.1 + Pi.single j 1, hs⟩
      have hx : x ∈ cell V0 := by
        simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, rfl⟩
      have hy : y ∈ cell V0 := by
        simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, h.symm⟩
      simp only [Sym2.lift_mk, Sym2.map_mk, Sym2.mk_isDiag_iff]
      rw [Finset.sum_eq_single V0]
      · rw [if_pos hsup.symm]
        rw [Finset.sum_eq_single (σ V0)]
        · simp only [if_true]
          simp only [σ, if_pos hx, if_pos hy]
          by_cases hpq : P x = P y <;> simp [hpq]
        · intro τ _ hτ
          simp [hτ]
        · simp
      · intro V _ hV
        rw [if_neg]
        intro hV'
        exact hV (Subtype.ext (hV'.trans hsup))
      · simp
