-- Prove2me | solution 1 for NashOrTriangle.binary_dH_le
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:00:28.882483+00:00
-- url     : https://prove2.me/submissions/963a8556-94f3-4f9b-928b-86105e831a48

import Mathlib
import Definitions.hex_a0.hex_32.Def_NashOrTriangle_IsPayoff
import Definitions.hex_93.hex_f4.Def_NashOrTriangle_IsBinary
import Definitions.hex_11.hex_07.Def_NashOrTriangle_HasTriangle
import Definitions.hex_40.hex_67.Def_NashOrTriangle_TriangleDimLE

open NashOrTriangle

namespace NashOrTriangleAux

theorem tri_of {A B : Type} (M : A → B → ℚ) (hB : IsBinary M) {n : ℕ} (a : Fin n → A)
    (b : Fin n → B) (ha : Function.Injective a) (hb : Function.Injective b) (lo hi : ℝ)
    (hlo : lo < 1) (hhi : 0 < hi)
    (h : ∀ i j, (i ≤ j → hi ≤ (M (a i) (b j) : ℝ)) ∧ (j < i → (M (a i) (b j) : ℝ) ≤ lo)) :
    IsTriangle M a b := by
  refine ⟨ha, hb, fun i j => ⟨fun h1 => ?_, fun hij => ?_⟩⟩
  · by_contra hc
    have h2 := (h i j).2 (not_le.mp hc)
    rw [h1] at h2
    push_cast at h2
    linarith
  · rcases hB (a i) (b j) with h0 | h1
    · have h2 := (h i j).1 hij
      rw [h0] at h2
      push_cast at h2
      linarith
    · exact h1

end NashOrTriangleAux

theorem solution {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : A → B → ℚ) (hP : IsPayoff M) (hB : IsBinary M) (t : ℕ) (hT : ¬ HasTriangle M t)
    (u : ℝ) (hu : 0 < u) : TriangleDimLE M u t := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    exact absurd ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩ hT
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hM0 : ∀ x y, (0 : ℝ) ≤ (M x y : ℝ) := fun x y => by exact_mod_cast (hP x y).1
  have hM1 : ∀ x y, (M x y : ℝ) ≤ 1 := fun x y => by exact_mod_cast (hP x y).2
  constructor
  · rintro ⟨a, b, ha, hb, θ, h⟩
    have h1 := (h (Fin.last _) 0).2 Fin.last_pos
    have h2 := (h 0 0).1 le_rfl
    have h3 := hM0 (a (Fin.last _)) (b 0)
    have h4 := hM1 (a 0) (b 0)
    refine hT ⟨fun i => a i.castSucc, fun j => b j.castSucc,
      NashOrTriangleAux.tri_of M hB _ _ (ha.comp (Fin.castSucc_injective _))
        (hb.comp (Fin.castSucc_injective _)) θ (θ + u) (by linarith) (by linarith)
        fun i j => ⟨fun hij => ?_, fun hji => ?_⟩⟩
    · exact (h i.castSucc j.castSucc).1 (Fin.castSucc_le_castSucc_iff.mpr hij)
    · exact (h i.castSucc j.castSucc).2 (Fin.castSucc_lt_castSucc_iff.mpr hji)
  · rintro ⟨a, b, ha, hb, θ, h⟩
    have h1 := (h (Fin.last _) 0).2 Fin.last_pos
    have h2 := (h 0 0).1 le_rfl
    have h3 := hM1 (a (Fin.last _)) (b 0)
    have h4 := hM0 (a 0) (b 0)
    simp only [complement] at h1 h2
    push_cast at h1 h2
    refine hT ⟨fun i => a (Fin.rev i).succ, fun j => b (Fin.rev j).castSucc,
      NashOrTriangleAux.tri_of M hB _ _ (ha.comp ((Fin.succ_injective _).comp Fin.rev_injective))
        (hb.comp ((Fin.castSucc_injective _).comp Fin.rev_injective)) (1 - θ - u) (1 - θ)
        (by linarith) (by linarith) fun i j => ⟨fun hij => ?_, fun hji => ?_⟩⟩
    · have hi := i.isLt
      have hj := j.isLt
      have hij' : (i : ℕ) ≤ j := hij
      have h5 := (h (Fin.rev i).succ (Fin.rev j).castSucc).2 (Fin.lt_def.mpr (by
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        omega))
      simp only [complement] at h5
      push_cast at h5
      linarith
    · have hi := i.isLt
      have hj := j.isLt
      have hji' : (j : ℕ) < i := hji
      have h5 := (h (Fin.rev i).succ (Fin.rev j).castSucc).1 (Fin.le_def.mpr (by
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        omega))
      simp only [complement] at h5
      push_cast at h5
      linarith
