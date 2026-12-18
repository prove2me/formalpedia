-- Prove2me | solution 1 for SelectionBiasReg.lemma_C_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:54:06.622391+00:00
-- url     : https://prove2.me/submissions/e2c58981-4a20-4870-b656-16bde6026bf6

import Mathlib
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions
import Theorems.hex_05.hex_c1.Thm_KannanLattice_Pack_card_le_of_separated

open MeasureTheory ProbabilityTheory SelectionBiasReg

theorem solution {d : ℕ} (Xs : Set (Rd d)) (R B : ℝ) (hR : 0 ≤ R) (hXs : ∀ x ∈ Xs, ‖x‖ ≤ R)
    (hB : 0 < B) (hBR : B * R ≤ 1) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ Fζ : Finset (Xs → ℝ), (↑Fζ : Set (Xs → ℝ)) ⊆ c4F Xs B ∧
      (∀ f ∈ c4F Xs B, ∃ g ∈ Fζ, ∀ x : Xs, |f x - g x| ≤ ζ) ∧
      (Fζ.card : ℝ) ≤ (1 + 2 * B * R / ζ) ^ d := by
  classical
  rcases hR.eq_or_lt with hR0 | hRpos
  · -- R = 0: every covariate is the origin
    subst hR0
    refine ⟨{fun _ => 0}, ?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨0, by simp [hB.le], fun x => by simp⟩
    · rintro f ⟨w, -, hw⟩
      refine ⟨_, Finset.mem_singleton_self _, fun x => ?_⟩
      have hx : (x : Rd d) = 0 := norm_le_zero_iff.mp (hXs x x.2)
      rw [hw x, hx]; simp [hζ.le]
    · simp
  · set δ := ζ / R with hδdef
    have hδ : 0 < δ := div_pos hζ hRpos
    let P : Finset (Rd d) → Prop := fun S =>
      (∀ x ∈ S, ‖x - 0‖ ≤ B) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖
    set N : ℝ := ((2 * B + δ) / δ) ^ Module.finrank ℝ (Rd d) with hN
    have hcard : ∀ S, P S → (S.card : ℝ) ≤ N := fun S hS =>
      KannanLattice.Pack.card_le_of_separated S 0 B δ hB.le hδ hS.1 hS.2
    let K : Set ℕ := {n | ∃ S, P S ∧ S.card = n}
    have hKne : K.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hKbdd : BddAbove K := ⟨⌊N⌋₊, by
      rintro n ⟨S, hS, rfl⟩
      exact Nat.le_floor (hcard S hS)⟩
    obtain ⟨S, hS, hSc⟩ := Nat.sSup_mem hKne hKbdd
    -- maximality: every point of the ball is δ-close to S
    have hnear : ∀ w : Rd d, ‖w‖ ≤ B → ∃ s ∈ S, ‖w - s‖ < δ := by
      intro w hw
      by_contra hcon
      push_neg at hcon
      have hwS : w ∉ S := fun h => by
        have := hcon w h; simp at this; linarith
      have hP : P (insert w S) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa using hw
          · exact hS.1 x hx
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hx' | hx' <;>
            rcases Finset.mem_insert.mp hy with hy' | hy'
          · exact absurd (hx'.trans hy'.symm) hxy
          · rw [hx']; exact hcon y hy'
          · rw [hy', norm_sub_rev]; exact hcon x hx'
          · exact hS.2 x hx' y hy' hxy
      have hmem : (insert w S).card ∈ K := ⟨_, hP, rfl⟩
      have := le_csSup hKbdd hmem
      rw [Finset.card_insert_of_notMem hwS, ← hSc] at this
      omega
    let emb : Rd d → (Xs → ℝ) := fun s x => inner ℝ s (x : Rd d)
    refine ⟨S.image emb, ?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.coe_image] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      exact ⟨s, by simpa using hS.1 s hs, fun x => rfl⟩
    · rintro f ⟨w, hw, hfw⟩
      obtain ⟨s, hs, hws⟩ := hnear w hw
      refine ⟨emb s, Finset.mem_image_of_mem _ hs, fun x => ?_⟩
      rw [hfw x]
      show |inner ℝ w (x : Rd d) - inner ℝ s (x : Rd d)| ≤ ζ
      rw [← inner_sub_left]
      calc |inner ℝ (w - s) (x : Rd d)| ≤ ‖w - s‖ * ‖(x : Rd d)‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * R := mul_le_mul hws.le (hXs x x.2) (norm_nonneg _) hδ.le
        _ = ζ := by rw [hδdef]; field_simp
    · calc ((S.image emb).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
        _ ≤ N := hcard S hS
        _ = (1 + 2 * B * R / ζ) ^ d := by
          rw [hN, finrank_euclideanSpace_fin]
          congr 1
          rw [hδdef]; field_simp; ring
