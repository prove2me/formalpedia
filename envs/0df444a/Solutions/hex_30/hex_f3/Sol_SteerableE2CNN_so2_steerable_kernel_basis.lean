-- Prove2me | solution 1 for SteerableE2CNN.so2_steerable_kernel_basis
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:20:33.070898+00:00
-- url     : https://prove2.me/submissions/7ad0a96a-c328-437f-82d2-57a1e7694c53

import Mathlib
import Definitions.hex_58.hex_dc.Def_SteerableE2CNN_Basic

open Matrix MeasureTheory

namespace SteerableE2CNN

theorem _root_.solution (m n : ℕ)
    (κ : Plane → Matrix (Fin (so2Dim m)) (Fin (so2Dim n)) ℝ) :
    (KernelConstraint rotMat (so2Irrep m) (so2Irrep n) κ ↔
      ∃ w : Fin (so2BasisCard m n) → ℝ → ℝ,
        (∀ b, so2BasisFreq m n b ≠ 0 → w b 0 = 0) ∧
        ∀ r : ℝ, 0 ≤ r → ∀ φ : ℝ, κ (polar r φ) = ∑ b, w b r • so2Basis m n b φ) ∧
    LinearIndependent ℝ (so2Basis m n) := by
  classical
  letI : NeZero (so2Dim 0) := ⟨by decide⟩
  have cover (x : Plane) : ∃ r : ℝ, 0 ≤ r ∧ ∃ φ, x = polar r φ := by
    let z : ℂ := ⟨x 0, x 1⟩
    refine ⟨‖z‖, norm_nonneg _, z.arg, ?_⟩
    funext i
    fin_cases i
    · exact (Complex.norm_mul_cos_arg z).symm
    · exact (Complex.norm_mul_sin_arg z).symm
  have act (t r p : ℝ) : rotMat t *ᵥ polar r p = polar r (t+p) := by
    funext i
    fin_cases i <;> simp [rotMat, polar, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add] <;> ring
  have invrot (t : ℝ) : (rotMat t)⁻¹ = rotMat (-t) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  constructor
  swap
  · cases m <;> cases n
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (0 : Fin 1)) h
      change c 0 * (1 : ℝ) = 0 at e00
      fin_cases i
      change c 0 = 0
      simpa using e00
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 2 → ℝ at c
      change Fin 2 at i
      erw [Fin.sum_univ_two] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (0 : Fin 2)) h
      change c 0 * _ + c 1 * _ = 0 at e00
      have e01 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (1 : Fin 2)) h
      change c 0 * _ + c 1 * _ = 0 at e01
      norm_num [so2BasisCard, so2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e01
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e01]
      · change c 1 = 0
        linarith only [e00, e01]
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 2 → ℝ at c
      change Fin 2 at i
      erw [Fin.sum_univ_two] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (0 : Fin 1)) h
      change c 0 * _ + c 1 * _ = 0 at e00
      have e10 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (0 : Fin 1)) h
      change c 0 * _ + c 1 * _ = 0 at e10
      norm_num [so2BasisCard, so2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e10
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e10]
      · change c 1 = 0
        linarith only [e00, e10]
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 4 → ℝ at c
      change Fin 4 at i
      erw [Fin.sum_univ_four] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (0 : Fin 2)) h
      change c 0 * _ + c 1 * _ + c 2 * _ + c 3 * _ = 0 at e00
      have e01 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (1 : Fin 2)) h
      change c 0 * _ + c 1 * _ + c 2 * _ + c 3 * _ = 0 at e01
      have e10 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (0 : Fin 2)) h
      change c 0 * _ + c 1 * _ + c 2 * _ + c 3 * _ = 0 at e10
      have e11 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (1 : Fin 2)) h
      change c 0 * _ + c 1 * _ + c 2 * _ + c 3 * _ = 0 at e11
      norm_num [so2BasisCard, so2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e01 e10 e11
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e01, e10, e11]
      · change c 1 = 0
        linarith only [e00, e01, e10, e11]
      · change c 2 = 0
        linarith only [e00, e01, e10, e11]
      · change c 3 = 0
        linarith only [e00, e01, e10, e11]
  · cases m <;> cases n
    case zero.zero =>
      constructor
      · intro h
        refine ⟨fun _ r => κ (polar r 0) 0 0, ?_, ?_⟩
        · simp [so2BasisFreq]
        · intro r hr p
          have e := h p (polar r 0)
          rw [act, add_zero] at e
          erw [Fin.sum_univ_one]
          ext i j
          change Fin 1 at i j
          fin_cases i
          fin_cases j
          change κ (polar r p) (0 : Fin 1) (0 : Fin 1) = κ (polar r 0) (0 : Fin 1) (0 : Fin 1) * (1 : ℝ)
          rw [mul_one]
          simp only [so2Irrep, Matrix.one_mul, inv_one, Matrix.mul_one] at e
          exact congrArg (fun (A : Matrix (Fin 1) (Fin 1) ℝ) => A 0 0) e
      · rintro ⟨w, _, h⟩ t x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [act, h r hr (t+p), h r hr p]
        simp [so2Basis, so2Irrep]
    case zero.succ k =>
      change Plane → Matrix (Fin 1) (Fin 2) ℝ at κ
      let V (a b t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
        a • !![Real.cos t, Real.sin t] + b • !![Real.cos (t+Real.pi/2), Real.sin (t+Real.pi/2)]
      have move (a b t p : ℝ) : V a b (t+p) = (V a b p) * rotMat (-(t)) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [V, rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
      have seed (A : Matrix (Fin 1) (Fin 2) ℝ) : V (A (0 : Fin 1) (0 : Fin 2)) (A (0 : Fin 1) (1 : Fin 2)) 0 = A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [V]
      have half (A : Matrix (Fin 1) (Fin 2) ℝ) : A * rotMat (-(Real.pi)) = -A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
      have expand (w : Fin 2 → ℝ) (p : ℝ) :
          (∑ i : Fin 2, w i • so2Basis 0 (k+1) i p) = V (w 0) (w 1) (((k+1 : ℕ) : ℝ)*p) := by
        rw [Fin.sum_univ_two]
        ext i j
        change Fin 1 at i
        change Fin 2 at j
        fin_cases i <;> fin_cases j <;>
          change w 0 * _ + w 1 * _ = _
        all_goals simp [so2Basis, V]
      constructor
      · intro h
        refine ⟨fun b r => κ (polar r 0) (0 : Fin 1) b, ?_, ?_⟩
        · intro b _
          have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hp : ((k+1 : ℕ) : ℝ) * (Real.pi / ((k+1 : ℕ) : ℝ)) = Real.pi := by field_simp
          have e := h (Real.pi / ((k+1 : ℕ) : ℝ)) (polar 0 0)
          rw [act, add_zero] at e
          simp only [so2Irrep, hp, Matrix.one_mul, Matrix.mul_one, inv_one] at e
          erw [invrot] at e
          try erw [Matrix.one_mul] at e
          erw [half] at e
          have z := congrArg (fun (A : Matrix (Fin 1) (Fin 2) ℝ) => A (0 : Fin 1) b) e
          change κ _ (0 : Fin 1) b = -κ _ (0 : Fin 1) b at z
          simp only [polar, zero_mul] at z ⊢
          linarith
        · intro r hr p
          have e := h p (polar r 0)
          rw [act, add_zero] at e
          rw [e]
          erw [expand]
          simp only [so2Irrep, Matrix.one_mul, Matrix.mul_one, inv_one]
          erw [invrot]
          let A := κ (polar r 0)
          have hm := move (A (0 : Fin 1) (0 : Fin 2)) (A (0 : Fin 1) (1 : Fin 2)) (((k+1 : ℕ) : ℝ)*p) 0
          rw [add_zero, seed A] at hm
          try erw [Matrix.one_mul]
          exact hm.symm
      · rintro ⟨w, _, h⟩ t x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [act, h r hr (t+p), h r hr p]
        erw [expand, expand]
        simp only [so2Irrep, Matrix.one_mul, Matrix.mul_one, inv_one, mul_add]
        erw [invrot]
        try erw [Matrix.one_mul]
        exact move _ _ _ _
    case succ.zero k =>
      change Plane → Matrix (Fin 2) (Fin 1) ℝ at κ
      let V (a b t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
        a • !![Real.cos t; Real.sin t] + b • !![Real.cos (t+Real.pi/2); Real.sin (t+Real.pi/2)]
      have move (a b t p : ℝ) : V a b (t+p) = rotMat (t) * (V a b p) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [V, rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
      have seed (A : Matrix (Fin 2) (Fin 1) ℝ) : V (A (0 : Fin 2) (0 : Fin 1)) (A (1 : Fin 2) (0 : Fin 1)) 0 = A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [V]
      have half (A : Matrix (Fin 2) (Fin 1) ℝ) : rotMat (Real.pi) * A = -A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
      have expand (w : Fin 2 → ℝ) (p : ℝ) :
          (∑ i : Fin 2, w i • so2Basis (k+1) 0 i p) = V (w 0) (w 1) (((k+1 : ℕ) : ℝ)*p) := by
        rw [Fin.sum_univ_two]
        ext i j
        change Fin 2 at i
        change Fin 1 at j
        fin_cases i <;> fin_cases j <;>
          change w 0 * _ + w 1 * _ = _
        all_goals simp [so2Basis, V]
      constructor
      · intro h
        refine ⟨fun b r => κ (polar r 0) b (0 : Fin 1), ?_, ?_⟩
        · intro b _
          have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hp : ((k+1 : ℕ) : ℝ) * (Real.pi / ((k+1 : ℕ) : ℝ)) = Real.pi := by field_simp
          have e := h (Real.pi / ((k+1 : ℕ) : ℝ)) (polar 0 0)
          rw [act, add_zero] at e
          simp only [so2Irrep, hp, Matrix.one_mul, Matrix.mul_one, inv_one] at e
          skip
          try erw [Matrix.one_mul] at e
          erw [half] at e
          have z := congrArg (fun (A : Matrix (Fin 2) (Fin 1) ℝ) => A b (0 : Fin 1)) e
          change κ _ b (0 : Fin 1) = -κ _ b (0 : Fin 1) at z
          simp only [polar, zero_mul] at z ⊢
          linarith
        · intro r hr p
          have e := h p (polar r 0)
          rw [act, add_zero] at e
          rw [e]
          erw [expand]
          simp only [so2Irrep, Matrix.one_mul, Matrix.mul_one, inv_one]
          skip
          let A := κ (polar r 0)
          have hm := move (A (0 : Fin 2) (0 : Fin 1)) (A (1 : Fin 2) (0 : Fin 1)) (((k+1 : ℕ) : ℝ)*p) 0
          rw [add_zero, seed A] at hm
          try erw [Matrix.one_mul]
          exact hm.symm
      · rintro ⟨w, _, h⟩ t x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [act, h r hr (t+p), h r hr p]
        erw [expand, expand]
        simp only [so2Irrep, Matrix.one_mul, Matrix.mul_one, inv_one, mul_add]
        skip
        try erw [Matrix.one_mul]
        exact move _ _ _ _
    case succ.succ m n =>
      change Plane → Matrix (Fin 2) (Fin 2) ℝ at κ
      let M : ℝ := ((m+1 : ℕ) : ℝ)
      let N : ℝ := ((n+1 : ℕ) : ℝ)
      let X (a b t : ℝ) := a * Real.cos t - b * Real.sin t
      let Y (a b t : ℝ) := a * Real.sin t + b * Real.cos t
      let V (w : Fin 4 → ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
        !![X (w 0) (w 1) x + X (w 2) (w 3) y, -Y (w 0) (w 1) x + Y (w 2) (w 3) y;
           Y (w 0) (w 1) x + Y (w 2) (w 3) y, X (w 0) (w 1) x - X (w 2) (w 3) y]
      let coeff (A : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
        ![(A 0 0 + A 1 1)/2, (A 1 0 - A 0 1)/2, (A 0 0 - A 1 1)/2, (A 1 0 + A 0 1)/2]
      have seed (A : Matrix (Fin 2) (Fin 2) ℝ) : V (coeff A) 0 0 = A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [V, X, Y, coeff] <;> ring
      have move (w : Fin 4 → ℝ) (x y u v : ℝ) :
          rotMat u * V w x y * rotMat (-v) = V w (x+(u-v)) (y+(u+v)) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rotMat, V, X, Y, Matrix.mul_apply,
          Fin.sum_univ_two, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
      have expand (w : Fin 4 → ℝ) (p : ℝ) :
          (∑ b : Fin 4, w b • so2Basis (m+1) (n+1) b p) = V w ((M-N)*p) ((M+N)*p) := by
        rw [Fin.sum_univ_four]
        ext i j
        change Fin 2 at i j
        fin_cases i <;> fin_cases j <;>
          change w 0 * _ + w 1 * _ + w 2 * _ + w 3 * _ = _
        all_goals norm_num [so2Basis, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two,
          M, N, V, X, Y, Real.cos_add, Real.sin_add] <;> ring
      constructor
      · intro h
        let w (b : Fin 4) (r : ℝ) := coeff (κ (polar r 0)) b
        have orbit (r p : ℝ) : κ (polar r p) = V (fun b => w b r) ((M-N)*p) ((M+N)*p) := by
          have e := h p (polar r 0)
          rw [act, add_zero] at e
          change κ _ = rotMat (M*p) * κ (polar r 0) * (rotMat (N*p))⁻¹ at e
          rw [invrot] at e
          rw [e]
          conv_lhs => arg 1; arg 2; rw [← seed (κ (polar r 0))]
          rw [move]
          simp only [zero_add, sub_mul, add_mul]
          rfl
        refine ⟨w, ?_, ?_⟩
        · intro b hb
          have fixed (p : ℝ) : V (fun j => w j 0) 0 0 = V (fun j => w j 0) ((M-N)*p) ((M+N)*p) := by
            have e := (orbit 0 0).symm.trans ((show κ (polar 0 0) = κ (polar 0 p) by simp [polar]).trans (orbit 0 p))
            simpa only [mul_zero] using e
          change Fin 4 at b
          fin_cases b
          · have hn : M-N ≠ 0 := by
              intro hz
              have he : m+1 = n+1 := by
                have e := sub_eq_zero.mp hz
                dsimp only [M,N] at e
                exact_mod_cast e
              apply hb
              simp [so2BasisFreq, he]
            have e := congrArg (fun A => coeff A (0 : Fin 4)) (fixed (Real.pi/(M-N)))
            have hp : (M-N)*(Real.pi/(M-N)) = Real.pi := by field_simp
            simp [coeff, V, X, Y, hp] at e
            change w 0 0 = 0
            linarith
          · have hn : M-N ≠ 0 := by
              intro hz
              have he : m+1 = n+1 := by
                have e := sub_eq_zero.mp hz
                dsimp only [M,N] at e
                exact_mod_cast e
              apply hb
              simp [so2BasisFreq, he]
            have e := congrArg (fun A => coeff A (1 : Fin 4)) (fixed (Real.pi/(M-N)))
            have hp : (M-N)*(Real.pi/(M-N)) = Real.pi := by field_simp
            simp [coeff, V, X, Y, hp] at e
            change w 1 0 = 0
            linarith
          · have hn : M+N ≠ 0 := by
              dsimp [M,N]
              positivity
            have e := congrArg (fun A => coeff A (2 : Fin 4)) (fixed (Real.pi/(M+N)))
            have hp : (M+N)*(Real.pi/(M+N)) = Real.pi := by field_simp
            simp [coeff, V, X, Y, hp] at e
            change w 2 0 = 0
            linarith
          · have hn : M+N ≠ 0 := by
              dsimp [M,N]
              positivity
            have e := congrArg (fun A => coeff A (3 : Fin 4)) (fixed (Real.pi/(M+N)))
            have hp : (M+N)*(Real.pi/(M+N)) = Real.pi := by field_simp
            simp [coeff, V, X, Y, hp] at e
            change w 3 0 = 0
            linarith
        · intro r hr p
          erw [expand]
          exact orbit r p
      · rintro ⟨w, _, h⟩ t x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [act, h r hr _, h r hr _]
        erw [expand, expand]
        change V (fun b => w b r) ((M-N)*(t+p)) ((M+N)*(t+p)) = rotMat (M*t) * V (fun b => w b r) ((M-N)*p) ((M+N)*p) * (rotMat (N*t))⁻¹
        rw [invrot, move (fun b : Fin 4 => w b r) ((M-N)*p) ((M+N)*p) (M*t) (N*t)]
        congr 1 <;> ring

end SteerableE2CNN
