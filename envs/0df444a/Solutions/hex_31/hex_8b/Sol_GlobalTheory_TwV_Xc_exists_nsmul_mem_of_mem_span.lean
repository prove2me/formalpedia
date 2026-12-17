-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.exists_nsmul_mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:55:59.166666+00:00
-- url     : https://prove2.me/submissions/7eb43b53-f411-49b4-ac68-7bdb4dc9fbd3

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain TensorProduct
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)) {v : Fin N → E}
    (hv : v ∈ Submodule.span E (Lb : Set (Fin N → E))) : ∃ n : ℕ, 0 < n ∧ n • v ∈ Lb := by
  have key : ∀ c : E, ∃ m : ℕ, 0 < m ∧ ∃ o : 𝓞 E, (o : E) = (m : E) * c := by
    intro c
    obtain ⟨y, hy, hall⟩ := exists_integral_multiples ℤ ℚ ({c} : Finset E)
    have hint : IsIntegral ℤ (y • c) := hall c (by simp)
    have hmem : y • c ∈ integralClosure ℤ E := hint
    refine ⟨y.natAbs, Int.natAbs_pos.2 hy, ?_⟩
    rcases Int.natAbs_eq y with h' | h'
    · refine ⟨⟨y • c, hmem⟩, ?_⟩
      show y • c = ((y.natAbs : ℕ) : E) * c
      rw [zsmul_eq_mul]
      congr 1
      conv_lhs => rw [h']
      simp
    · refine ⟨-⟨y • c, hmem⟩, ?_⟩
      show -(y • c) = ((y.natAbs : ℕ) : E) * c
      rw [zsmul_eq_mul]
      have : (y : E) = -((y.natAbs : ℕ) : E) := by
        conv_lhs => rw [h']
        simp
      rw [this]; ring
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n1, hn1, h1⟩ := hx
    obtain ⟨n2, hn2, h2⟩ := hy
    refine ⟨n1 * n2, Nat.mul_pos hn1 hn2, ?_⟩
    have ex : (n1 * n2) • x = n2 • (n1 • x) := by rw [mul_comm, mul_smul]
    have ey : (n1 * n2) • y = n1 • (n2 • y) := mul_smul _ _ _
    rw [smul_add, ex, ey]
    exact Lb.add_mem (Lb.nsmul_mem h1 n2) (Lb.nsmul_mem h2 n1)
  | smul c x _ hx =>
    obtain ⟨n, hn, h⟩ := hx
    obtain ⟨m, hm, o, ho⟩ := key c
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have e : (m * n) • (c • x) = o • (n • x) := by
      funext i
      have h1 : ((m * n) • (c • x) : Fin N → E) i = ((m : E) * (n : E)) * (c * x i) := by
        simp
      have h2 : (o • (n • x) : Fin N → E) i = (o : E) * ((n : E) * x i) := by
        simp [Algebra.smul_def]
      rw [h1, h2, ho]
      ring
    rw [e]
    exact Lb.smul_mem _ h

