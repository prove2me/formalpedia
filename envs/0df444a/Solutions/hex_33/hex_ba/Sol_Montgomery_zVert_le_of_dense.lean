-- Prove2me | solution 1 for Montgomery.zVert_le_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:42:38.167222+00:00
-- url     : https://prove2.me/submissions/a79e860e-ac0f-4323-82da-0266218f03f7

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_90.hex_90.Thm_Montgomery_abs_zPair_sub_le
public import Theorems.hex_be.hex_fe.Thm_Montgomery_mem_nbrIn_iff
public import Theorems.hex_ef.hex_c2.Thm_Montgomery_nbrIn_subset
public import Theorems.hex_bb.hex_f9.Thm_Montgomery_sum_zPair_nbrIn


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hr : 3 ≤ r)
    (hδ8 : δ * (8 * r) ≤ 1) (hδ9 : 9 * (δ * r) ≤ 1) (x : V) :
    (zVert r G x : ℝ) ≤ 2 * (k G part univ / n) := by
  have hG := hD.partite
  have hn : 0 < n := hD.pos x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 2 ≤ r := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin r, i ≠ part x := by
    by_cases h : part x = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  have hz2 : ∀ u, G.Adj x u → (zPair r G x u : ℝ) ≤ 2 * (k G part univ / n ^ 2) := by
    intro u hu
    have := (abs_le.1 (abs_zPair_sub_le hD hr hδ8 hn hu)).2
    have hA0 : (0 : ℝ) ≤ k G part univ / n ^ 2 := by positivity
    nlinarith
  rw [← sum_zPair_nbrIn hG hi]
  calc ∑ u ∈ nbrIn G part x i, (zPair r G x u : ℝ)
      ≤ ∑ _u ∈ nbrIn G part x i, 2 * (k G part univ / n ^ 2 : ℝ) :=
        sum_le_sum fun u hu => hz2 u (mem_nbrIn_iff.1 hu).1
    _ = #(nbrIn G part x i) * (2 * (k G part univ / n ^ 2)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (2 * (k G part univ / n ^ 2)) := by
        gcongr
        have := card_le_card (nbrIn_subset (G := G) (part := part) x i)
        rw [hD.card_part] at this
        exact_mod_cast this
    _ = 2 * (k G part univ / n) := by
        field_simp
end Montgomery
