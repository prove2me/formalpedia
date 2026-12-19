-- Prove2me | solution 1 for ProperEqExtensive.Sec5.planMixture_floor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:18:22.62085+00:00
-- url     : https://prove2.me/submissions/132a50eb-d301-4572-8e66-712b429bce27

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_db.hex_20.Thm_ProperEqExtensive_Sec5_planMixture_seqProperBR

namespace ProperEqExtensive.PMF

open ProperEqExtensive TFDP Classical

lemma pure_mem (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure) :
    ∀ τ, s τ = 0 ∨ s τ = 1 := by
  unfold TFDP.pure at hs
  rw [Finset.mem_image] at hs
  obtain ⟨b, -, rfl⟩ := hs
  intro τ; unfold TFDP.toReal; split_ifs <;> simp

theorem main (T : TFDP) (u : Fin T.m → ℝ) (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ)
    (hb : ∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ)
    (hπ : ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    T.IsSeqProperBRFloor u ε
      (fun τ => (∑ σ, (ε / 2) ^ (π σ : ℕ) * b σ τ) / ∑ σ, (ε / 2) ^ (π σ : ℕ)) := by
  have hbr := (Sec5.planMixture_seqProperBR T u).1 π b hb hπ ε hε hε1
  refine ⟨hbr.1, fun τ => ?_, hbr.2.2⟩
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [hη]; linarith
  have hZ : ∑ σ, η ^ (π σ : ℕ) = ∑ k : Fin T.m, η ^ (k : ℕ) := Equiv.sum_comp π (fun k => η ^ (k : ℕ))
  have hZpos : 0 < ∑ k : Fin T.m, η ^ (k : ℕ) :=
    Finset.sum_pos (fun k _ => pow_pos hη0 _) ⟨T.root, Finset.mem_univ _⟩
  -- η · Z ≤ 1
  have hηZ : η * ∑ k : Fin T.m, η ^ (k : ℕ) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => η ^ k) T.m, Finset.mul_sum]
    have : ∑ k ∈ Finset.range T.m, η * η ^ k = ∑ k ∈ Finset.Ico 1 (T.m + 1), η ^ k := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    calc ∑ k ∈ Finset.Ico 1 (T.m + 1), η ^ k ≤ η ^ 1 / (1 - η) :=
          geom_sum_Ico_le_of_lt_one hη0.le (by linarith)
      _ ≤ 1 := by rw [div_le_one (by linarith)]; simp; linarith
  -- the numerator at τ is at least the weight of `b τ`
  have hbs : ∀ σ, ∀ τ, b σ τ = 0 ∨ b σ τ = 1 := fun σ => pure_mem T (Finset.mem_filter.1 (hb σ).1).1
  have hbτ : b τ τ = 1 := (Finset.mem_filter.1 (hb τ).1).2
  have hNlow : η ^ (π τ : ℕ) ≤ ∑ σ, η ^ (π σ : ℕ) * b σ τ := by
    have := Finset.single_le_sum (f := fun σ => η ^ (π σ : ℕ) * b σ τ)
      (fun σ _ => mul_nonneg (pow_pos hη0 _).le (by rcases hbs σ τ with h | h <;> simp [h]))
      (Finset.mem_univ τ)
    simpa [hbτ] using this
  have hpow : η ^ T.m ≤ η * η ^ (π τ : ℕ) := by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hη0.le (by linarith) (by have := (π τ).2; omega)
  show η ^ T.m ≤ (∑ σ, η ^ (π σ : ℕ) * b σ τ) / ∑ σ, η ^ (π σ : ℕ)
  rw [hZ, le_div_iff₀ hZpos]
  calc η ^ T.m * ∑ k : Fin T.m, η ^ (k : ℕ) ≤ η * η ^ (π τ : ℕ) * ∑ k : Fin T.m, η ^ (k : ℕ) :=
        mul_le_mul_of_nonneg_right hpow hZpos.le
    _ = η ^ (π τ : ℕ) * (η * ∑ k : Fin T.m, η ^ (k : ℕ)) := by ring
    _ ≤ η ^ (π τ : ℕ) * 1 := mul_le_mul_of_nonneg_left hηZ (pow_pos hη0 _).le
    _ ≤ ∑ σ, η ^ (π σ : ℕ) * b σ τ := by rw [mul_one]; exact hNlow

end ProperEqExtensive.PMF

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ)
    (hb : ∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ)
    (hπ : ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    T.IsSeqProperBRFloor u ε
      (fun τ => (∑ σ, (ε / 2) ^ (π σ : ℕ) * b σ τ) / ∑ σ, (ε / 2) ^ (π σ : ℕ)) :=
  ProperEqExtensive.PMF.main T u π b hb hπ ε hε hε1
