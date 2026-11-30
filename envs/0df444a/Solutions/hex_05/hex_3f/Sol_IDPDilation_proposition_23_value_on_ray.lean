-- Prove2me | solution 1 for IDPDilation.proposition_23_value_on_ray
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:45.877132+00:00
-- url     : https://prove2.me/submissions/4f660d88-407b-440c-826a-94e4d4762af9

import Mathlib
import Theorems.hex_24.hex_46.Thm_IDPDilation_proposition_23_unique_solution
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

namespace IDPDilation.P23VR

open FourBlockIP.FPT

section
variable {Γ : ℕ} (f : SepConvexExt Γ) (Lr : ℝ) (hL1 : 1 ≤ Lr)
  (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x then ((Lr ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
include hL1 hf

theorem coord_nonneg (j : Fin Γ) (x : ℝ) : 0 ≤ f.coord j x := by
  rw [hf]
  split_ifs with h
  · have : (0 : ℝ) ≤ Lr ^ (Γ - 1 - j.val) * x :=
      mul_nonneg (pow_nonneg (by linarith) _) h
    exact_mod_cast this
  · exact le_top

theorem term_le_eval (x : Fin Γ → ℝ) (j : Fin Γ) : f.coord j (x j) ≤ f.eval x := by
  unfold SepConvexExt.eval
  exact Finset.single_le_sum (f := fun k => f.coord k (x k))
    (fun k _ => coord_nonneg f Lr hL1 hf k (x k)) (Finset.mem_univ j)

theorem eval_single (j0 : Fin Γ) (M : ℕ) :
    f.eval (castVec (Pi.single j0 (M : ℤ))) = ((Lr ^ (Γ - 1 - j0.val) * M : ℝ) : EReal) := by
  classical
  unfold SepConvexExt.eval
  rw [Finset.sum_eq_single j0]
  · rw [hf]; simp [castVec]
  · intro b _ hb
    rw [hf]; simp [castVec, Pi.single_apply, hb]
  · simp

theorem eval_zero : f.eval (castVec (fun _ : Fin Γ => (0 : ℤ))) = 0 := by
  unfold SepConvexExt.eval
  apply Finset.sum_eq_zero
  intro j _
  rw [hf]; simp [castVec]

end

end IDPDilation.P23VR

open IDPDilation

theorem solution (Γ : ℕ) (f : SepConvexExt Γ) (Lr : ℝ) (hL1 : 1 ≤ Lr)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x then ((Lr ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (M : ℕ) (hlt : (M : ℝ) < Lr) (j0 : Fin Γ) :
    valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M
      (fun a => ((j0.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) =
      ((M * Lr ^ (Γ - 1 - j0.val) : ℝ) : EReal) := by
  classical
  set A := (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) with hA
  apply le_antisymm
  · -- upper bound: x = M e_{j0}
    have hx : (fun a => ∑ j, A a j * (Pi.single j0 (M : ℤ) : Fin Γ → ℤ) j) =
        0 + M • (fun a : Fin 2 => ((j0.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) := by
      funext a
      rw [Finset.sum_eq_single j0]
      · simp [hA]; ring
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
    calc valueFn A f 0 M _ ≤ f.eval (castVec (Pi.single j0 (M : ℤ))) := sInf_le ⟨_, hx, rfl⟩
      _ = ((Lr ^ (Γ - 1 - j0.val) * M : ℝ) : EReal) := P23VR.eval_single f Lr hL1 hf j0 M
      _ = ((M * Lr ^ (Γ - 1 - j0.val) : ℝ) : EReal) := by rw [mul_comm]
  · apply le_sInf
    rintro v ⟨x, hx, rfl⟩
    have r0 : ∑ j : Fin Γ, (((j : ℕ) : ℤ) + 1) * x j = (M : ℤ) * (((j0 : ℕ) : ℤ) + 1) := by
      have h := congrFun hx 0
      simp [hA] at h
      push_cast at h ⊢
      linarith
    have r1 : ∑ j : Fin Γ, (((j : ℕ) : ℤ) + 1) ^ 2 * x j = (M : ℤ) * (((j0 : ℕ) : ℤ) + 1) ^ 2 := by
      have h := congrFun hx 1
      simp [hA] at h
      push_cast at h ⊢
      linarith
    by_cases hneg : ∃ j, x j < 0
    · obtain ⟨j, hj⟩ := hneg
      have h1 := P23VR.term_le_eval f Lr hL1 hf (castVec x) j
      have htop : f.coord j (castVec x j) = ⊤ := by
        rw [hf, if_neg (by simp only [castVec, not_le]; exact_mod_cast hj)]
      rw [htop, top_le_iff] at h1
      rw [h1]; exact le_top
    push Not at hneg
    by_cases hlow : ∀ j : Fin Γ, (j : ℕ) + 1 < (j0 : ℕ) + 1 → x j = 0
    · -- uniqueness: x = M e_{j0}
      have hU := IDPDilation.proposition_23_unique_solution Γ ((j0 : ℕ) + 1) M (by omega) (by omega)
        (fun j => (x j).toNat)
        (by
          have : ((∑ j : Fin Γ, ((j : ℕ) + 1) * (x j).toNat : ℕ) : ℤ) = ((M * ((j0 : ℕ) + 1) : ℕ) : ℤ) := by
            push_cast
            rw [← r0]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Int.toNat_of_nonneg (hneg j)]
          exact_mod_cast this)
        (by
          have : ((∑ j : Fin Γ, ((j : ℕ) + 1) ^ 2 * (x j).toNat : ℕ) : ℤ) = ((M * ((j0 : ℕ) + 1) ^ 2 : ℕ) : ℤ) := by
            push_cast
            rw [← r1]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Int.toNat_of_nonneg (hneg j)]
          exact_mod_cast this)
        (fun j hj => by
          have := hlow j hj
          simp [this])
      have hxeq : x = Pi.single j0 (M : ℤ) := by
        funext j
        have h := hU j
        have hx0 := Int.toNat_of_nonneg (hneg j)
        by_cases hj : j = j0
        · subst hj
          simp only [if_true] at h
          rw [Pi.single_eq_same, ← hx0, h]
        · have hne : (j : ℕ) + 1 ≠ (j0 : ℕ) + 1 := by
            intro h'; apply hj; ext; omega
          rw [if_neg hne] at h
          rw [Pi.single_eq_of_ne hj, ← hx0, h]; rfl
      rw [hxeq, P23VR.eval_single f Lr hL1 hf j0 M, mul_comm]
    · push Not at hlow
      obtain ⟨j, hj, hxj⟩ := hlow
      have hx1 : (1 : ℤ) ≤ x j := by have := hneg j; omega
      have h1 := P23VR.term_le_eval f Lr hL1 hf (castVec x) j
      have hcj : f.coord j (castVec x j) = ((Lr ^ (Γ - 1 - j.val) * (x j : ℝ) : ℝ) : EReal) := by
        rw [hf, if_pos (by simp only [castVec]; exact_mod_cast hneg j)]; rfl
      rw [hcj] at h1
      refine le_trans ?_ h1
      have hLpos : (0 : ℝ) < Lr := by linarith
      have hpow : Lr * Lr ^ (Γ - 1 - j0.val) ≤ Lr ^ (Γ - 1 - j.val) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hL1 (by omega)
      have hxr : (1 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx1
      have hpj : (0 : ℝ) ≤ Lr ^ (Γ - 1 - j.val) := by positivity
      have hp0 : (0 : ℝ) < Lr ^ (Γ - 1 - j0.val) := by positivity
      have : (M : ℝ) * Lr ^ (Γ - 1 - j0.val) ≤ Lr ^ (Γ - 1 - j.val) * (x j : ℝ) := by
        have hM : (M : ℝ) * Lr ^ (Γ - 1 - j0.val) ≤ Lr * Lr ^ (Γ - 1 - j0.val) :=
          mul_le_mul_of_nonneg_right hlt.le hp0.le
        nlinarith
      exact_mod_cast this
