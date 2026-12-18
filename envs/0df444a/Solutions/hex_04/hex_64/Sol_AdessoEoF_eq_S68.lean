-- Prove2me | solution 1 for AdessoEoF.eq_S68
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:33:45.887265+00:00
-- url     : https://prove2.me/submissions/69d2062e-e792-4b50-b201-eb74f80930cb

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal ComplexConjugate ComplexOrder

open AdessoEoF
open Matrix

namespace S68

/-- The Fock index `|m⟩_A |n⟩_B` of the two-mode system. -/
def ix (m n : ℕ) : TwoModeIdx := (fun _ => m, fun _ => n)

/-- `ℕ × ℕ ≃ TwoModeIdx`. -/
def E : ℕ × ℕ ≃ TwoModeIdx where
  toFun p := ix p.1 p.2
  invFun z := (z.1 (), z.2 ())
  left_inv _ := rfl
  right_inv z := Prod.ext (funext fun u => by cases u; rfl) (funext fun u => by cases u; rfl)

lemma E_apply (p : ℕ × ℕ) : E p = ix p.1 p.2 := rfl

lemma upd (m k : ℕ) : Function.update (fun _ : Unit => m) () k = fun _ => k := by
  funext u; cases u; simp

lemma aA_ix (f : TwoModeIdx → ℂ) (m n : ℕ) :
    aA () f (ix m n) = (Real.sqrt ((m : ℝ) + 1) : ℂ) * f (ix (m + 1) n) := by
  simp only [aA, lowerM, ix, upd]

lemma aAdag_ix (f : TwoModeIdx → ℂ) (m n : ℕ) :
    aAdag () f (ix m n) = if m = 0 then 0 else (Real.sqrt (m : ℝ) : ℂ) * f (ix (m - 1) n) := by
  simp only [aAdag, raiseM, ix, upd]

lemma bB_ix (f : TwoModeIdx → ℂ) (m n : ℕ) :
    bB () f (ix m n) = (Real.sqrt ((n : ℝ) + 1) : ℂ) * f (ix m (n + 1)) := by
  simp only [bB, lowerM, ix, upd]

lemma bBdag_ix (f : TwoModeIdx → ℂ) (m n : ℕ) :
    bBdag () f (ix m n) = if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * f (ix m (n - 1)) := by
  simp only [bBdag, raiseM, ix, upd]

section Density
variable {ι : Type*} [DecidableEq ι] {ρ : ι → ι → ℂ}

lemma herm (hρ : IsDensity ρ) (i j : ι) : ρ j i = conj (ρ i j) := by
  have hM := (hρ.1 {i, j}).1
  have hi : i ∈ ({i, j} : Finset ι) := by simp
  have hj : j ∈ ({i, j} : Finset ι) := by simp
  have := congrFun (congrFun hM ⟨j, hj⟩) ⟨i, hi⟩
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def] at this
  exact this.symm

lemma two_point (hρ : IsDensity ρ) (a b : ι) (hab : a ≠ b) (c d : ℂ) :
    0 ≤ (conj c * c * ρ a a + conj d * d * ρ b b + conj c * d * ρ a b +
      conj d * c * ρ b a).re := by
  set s : Finset ι := {a, b} with hs
  have hM := hρ.1 s
  let y : ι → ℂ := fun i => if i = a then c else d
  let x : s → ℂ := fun i => y i
  have h0 := hM.dotProduct_mulVec_nonneg x
  have key : star x ⬝ᵥ ((Matrix.of fun i j : s => ρ i j) *ᵥ x) =
      ∑ i ∈ s, ∑ j ∈ s, star (y i) * (ρ i j * y j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_coe_sort s]
  rw [key, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab] at h0
  have hya : y a = c := by simp [y]
  have hyb : y b = d := by simp [y, Ne.symm hab]
  rw [hya, hyb] at h0
  have h1 := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.add_re, RCLike.star_def] at h1 ⊢
  have e : ∀ (u v w : ℂ), (u * (v * w)).re = (u * w * v).re := fun u v w => by ring_nf
  linarith [e (conj c) (ρ a a) c, e (conj c) (ρ a b) d, e (conj d) (ρ b a) c,
    e (conj d) (ρ b b) d]

lemma diag_nonneg (hρ : IsDensity ρ) (a : ι) : 0 ≤ (ρ a a).re := by
  have hM := hρ.1 {a}
  let x : ({a} : Finset ι) → ℂ := fun _ => 1
  have h0 := hM.dotProduct_mulVec_nonneg x
  have key : star x ⬝ᵥ ((Matrix.of fun i j : ({a} : Finset ι) => ρ i j) *ᵥ x) = ρ a a := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, x, star_one,
      one_mul, mul_one]
    rw [Finset.sum_coe_sort {a} (fun i => ∑ j : ({a} : Finset ι), ρ i j)]
    simp
  rw [key] at h0
  exact (Complex.nonneg_iff.mp h0).1

lemma diag_im (hρ : IsDensity ρ) (a : ι) : (ρ a a).im = 0 := by
  have := herm hρ a a
  have h2 := congrArg Complex.im this
  simp at h2
  linarith

/-- Weighted Cauchy–Schwarz bound for the entries of a density matrix. -/
lemma entry_bound (hρ : IsDensity ρ) (a b : ι) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    2 * Real.sqrt (α * β) * ‖ρ a b‖ ≤ α * (ρ a a).re + β * (ρ b b).re := by
  by_cases hab : a = b
  · subst hab
    have hn : ‖ρ a a‖ = (ρ a a).re := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, diag_im hρ a]
      simp [Real.sqrt_sq (diag_nonneg hρ a)]
    rw [hn]
    have h1 : 2 * Real.sqrt (α * β) ≤ α + β := by
      have := Real.sqrt_mul_self (add_nonneg hα hβ)
      nlinarith [Real.sq_sqrt (mul_nonneg hα hβ), Real.sqrt_nonneg (α * β),
        sq_nonneg (Real.sqrt α - Real.sqrt β), Real.sq_sqrt hα, Real.sq_sqrt hβ,
        Real.sqrt_mul hα β]
    nlinarith [diag_nonneg hρ a]
  · by_cases h0 : ρ a b = 0
    · rw [h0, norm_zero, mul_zero]
      nlinarith [diag_nonneg hρ a, diag_nonneg hρ b]
    · -- phase `u = conj(ρ a b) / ‖ρ a b‖`
      set u : ℂ := conj (ρ a b) / (‖ρ a b‖ : ℂ) with hu
      have hn : (‖ρ a b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      have hcm : conj (ρ a b) * ρ a b = (‖ρ a b‖ : ℂ) ^ 2 := Complex.conj_mul' (ρ a b)
      have hu1 : conj u * u = 1 := by
        rw [hu, map_div₀, Complex.conj_conj, Complex.conj_ofReal, div_mul_div_comm,
          mul_comm (ρ a b), hcm]
        field_simp
      have hprod : u * ρ a b = (‖ρ a b‖ : ℂ) := by
        rw [hu, div_mul_eq_mul_div, hcm]
        field_simp
      have h := two_point hρ a b hab (Real.sqrt α : ℂ) (-(Real.sqrt β : ℂ) * u)
      rw [herm hρ a b] at h
      have e1 : conj ((Real.sqrt α : ℂ)) * (Real.sqrt α : ℂ) = (α : ℂ) := by
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα]
      have e2 : conj (-(Real.sqrt β : ℂ) * u) * (-(Real.sqrt β : ℂ) * u) = (β : ℂ) := by
        rw [map_mul, map_neg, Complex.conj_ofReal]
        calc (-(Real.sqrt β : ℂ)) * conj u * (-(Real.sqrt β : ℂ) * u)
            = ((Real.sqrt β * Real.sqrt β : ℝ) : ℂ) * (conj u * u) := by push_cast; ring
          _ = (β : ℂ) := by rw [Real.mul_self_sqrt hβ, hu1, mul_one]
      rw [e1, e2] at h
      have e3 : conj ((Real.sqrt α : ℂ)) * (-(Real.sqrt β : ℂ) * u) * ρ a b +
          conj (-(Real.sqrt β : ℂ) * u) * (Real.sqrt α : ℂ) * conj (ρ a b) =
          -(((2 * Real.sqrt α * Real.sqrt β * ‖ρ a b‖ : ℝ)) : ℂ) := by
        have : conj (-(Real.sqrt β : ℂ) * u) * conj (ρ a b) = conj (-(Real.sqrt β : ℂ) * (u * ρ a b)) := by
          rw [map_mul, map_mul, map_mul]; ring
        calc conj ((Real.sqrt α : ℂ)) * (-(Real.sqrt β : ℂ) * u) * ρ a b +
              conj (-(Real.sqrt β : ℂ) * u) * (Real.sqrt α : ℂ) * conj (ρ a b)
            = (Real.sqrt α : ℂ) * (-(Real.sqrt β : ℂ) * (u * ρ a b)) +
                (Real.sqrt α : ℂ) * conj (-(Real.sqrt β : ℂ) * (u * ρ a b)) := by
              rw [Complex.conj_ofReal, ← this]; ring
          _ = _ := by
              rw [hprod, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
              push_cast; ring
      have h' : 0 ≤ ((α : ℂ) * ρ a a + (β : ℂ) * ρ b b -
          (((2 * Real.sqrt α * Real.sqrt β * ‖ρ a b‖ : ℝ)) : ℂ)).re := by
        have : (α : ℂ) * ρ a a + (β : ℂ) * ρ b b + conj ((Real.sqrt α : ℂ)) *
            (-(Real.sqrt β : ℂ) * u) * ρ a b +
            conj (-(Real.sqrt β : ℂ) * u) * (Real.sqrt α : ℂ) * conj (ρ a b) =
            (α : ℂ) * ρ a a + (β : ℂ) * ρ b b -
              (((2 * Real.sqrt α * Real.sqrt β * ‖ρ a b‖ : ℝ)) : ℂ) := by
          rw [add_assoc, e3]; ring
        rw [← this]; exact h
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h'
      rw [Real.sqrt_mul hα]
      linarith

end Density

/-- `ℓ₁ = (t, 0, -1, 0)`: the quadrature `t x_A - x_B`. -/
def l1 (t : ℝ) : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![t, 0] ![-1, 0]
/-- `ℓ₂ = (0, t, 0, 1)`: the quadrature `t p_A + p_B`. -/
def l2 (t : ℝ) : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, t] ![0, 1]

/-- The two second moments add up to an explicit local expression. -/
lemma S_sum (t : ℝ) (g : TwoModeIdx → ℂ) (m n : ℕ) :
    (linComb (l1 t) (Rpair () ()))^[2] g (ix m n) + (linComb (l2 t) (Rpair () ()))^[2] g (ix m n) =
      ((t : ℂ) ^ 2 * (2 * (m : ℂ) + 1) + (2 * (n : ℂ) + 1)) * g (ix m n) -
        2 * (t : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
            g (ix (m + 1) (n + 1)) +
          (if m = 0 ∨ n = 0 then 0 else
            (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * g (ix (m - 1) (n - 1)))) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  simp only [linComb, Fintype.sum_sum_type, Fin.sum_univ_two, l1, l2, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Rpair]
  simp only [aA_ix, aAdag_ix, bB_ix, bBdag_ix]
  simp only [linComb, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Rpair]
  simp only [aA_ix, aAdag_ix, bB_ix, bBdag_ix]
  set c : ℂ := (Real.sqrt 2 : ℂ)⁻¹ with hc
  set d : ℂ := (Complex.I * (Real.sqrt 2 : ℂ))⁻¹ with hd
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hd2 : d ^ 2 = -1 / 2 := by
    rw [hd, inv_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  simp only [div_eq_mul_inv, ← hc, ← hd]
  have hsq : ∀ x : ℝ, 0 ≤ x → ((Real.sqrt x : ℂ)) ^ 2 = (x : ℂ) := fun x hx => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  rcases m with _ | _ | m <;> rcases n with _ | _ | n <;>
    simp <;> ring_nf <;> simp only [hc2, hd2] <;> ring_nf <;>
    simp (disch := positivity) only [hsq] <;> push_cast <;> ring_nf

/-- The diagonal term of `Tr(O ρ O†)` at `|m, n⟩`. -/
noncomputable def Tc (t : ℝ) (ρ : TwoModeIdx → TwoModeIdx → ℂ) (m n : ℕ) : ℂ :=
  (t : ℂ) ^ 2 * ((m : ℂ) + 1) * ρ (ix (m + 1) n) (ix (m + 1) n) +
    (if n = 0 then 0 else (n : ℂ) * ρ (ix m (n - 1)) (ix m (n - 1)) -
      (t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) *
        (ρ (ix (m + 1) n) (ix m (n - 1)) + ρ (ix m (n - 1)) (ix (m + 1) n)))

lemma T_eq (t : ℝ) (ρ : TwoModeIdx → TwoModeIdx → ℂ) (m n : ℕ) :
    eprOp false t () () (fun y => conj (eprOp false t () () (fun x => conj (ρ y x)) (ix m n)))
      (ix m n) = Tc t ρ m n := by
  have hsq : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := fun x hx => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  simp only [eprOp, Bool.false_eq_true, if_false, aA_ix, bBdag_ix]
  unfold Tc
  rcases n with _ | n
  · simp only [if_true, sub_zero, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_sub]
    rw [show (t : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℂ) * ((t : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℂ) *
        ρ (ix (m + 1) 0) (ix (m + 1) 0)))) = (t : ℂ) ^ 2 * ((Real.sqrt ((m : ℝ) + 1) : ℂ) *
        (Real.sqrt ((m : ℝ) + 1) : ℂ)) * ρ (ix (m + 1) 0) (ix (m + 1) 0) by ring]
    rw [hsq _ (by positivity)]
    push_cast; ring
  · simp only [Nat.succ_ne_zero, if_false, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      map_sub, Nat.add_sub_cancel]
    have h1 := hsq ((m : ℝ) + 1) (by positivity)
    have h2 := hsq (((n + 1 : ℕ) : ℝ)) (by positivity)
    push_cast at h1 h2 ⊢
    linear_combination ((t : ℂ) ^ 2 * ρ (ix (m + 1) (n + 1)) (ix (m + 1) (n + 1))) * h1 +
      (ρ (ix m n) (ix m n)) * h2

lemma T_re_nonneg (t : ℝ) (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (m n : ℕ) :
    0 ≤ (Tc t ρ m n).re := by
  unfold Tc
  rcases n with _ | n
  · simp only [if_true, add_zero]
    have := diag_nonneg hρ (ix (m + 1) 0)
    have e : ((t : ℂ) ^ 2 * ((m : ℂ) + 1) * ρ (ix (m + 1) 0) (ix (m + 1) 0)).re =
        (t ^ 2 * ((m : ℝ) + 1)) * (ρ (ix (m + 1) 0) (ix (m + 1) 0)).re := by
      rw [show ((t : ℂ) ^ 2 * ((m : ℂ) + 1)) = (((t ^ 2 * ((m : ℝ) + 1)) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.re_ofReal_mul]
    rw [e]; positivity
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have hab : ix (m + 1) (n + 1) ≠ ix m n := by
      intro h; have := congrArg (fun z : TwoModeIdx => z.1 ()) h; simp [ix] at this
    have h := two_point hρ (ix (m + 1) (n + 1)) (ix m n) hab
      ((t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) (-(Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ))
    have hsq : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := fun x hx => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
    have h1 := hsq ((m : ℝ) + 1) (by positivity)
    have h2 := hsq (((n + 1 : ℕ) : ℝ)) (by positivity)
    have e : (starRingEnd ℂ) ((t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) *
          ((t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) * ρ (ix (m + 1) (n + 1)) (ix (m + 1) (n + 1)) +
        (starRingEnd ℂ) (-(Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ)) *
          (-(Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ)) * ρ (ix m n) (ix m n) +
        (starRingEnd ℂ) ((t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) *
          (-(Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ)) * ρ (ix (m + 1) (n + 1)) (ix m n) +
        (starRingEnd ℂ) (-(Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ)) *
          ((t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) * ρ (ix m n) (ix (m + 1) (n + 1)) =
        (t : ℂ) ^ 2 * ((m : ℂ) + 1) * ρ (ix (m + 1) (n + 1)) (ix (m + 1) (n + 1)) +
          (((n + 1 : ℕ) : ℂ) * ρ (ix m n) (ix m n) -
            (t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ) *
              (ρ (ix (m + 1) (n + 1)) (ix m n) + ρ (ix m n) (ix (m + 1) (n + 1)))) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal]
      push_cast at h1 h2 ⊢
      linear_combination ((t : ℂ) ^ 2 * ρ (ix (m + 1) (n + 1)) (ix (m + 1) (n + 1))) * h1 +
        (ρ (ix m n) (ix m n)) * h2
    rw [e] at h
    exact h

/-! ### Reindexing sums over `ℕ × ℕ` -/

lemma hasSum_shiftA {f : ℕ × ℕ → ℝ} {a : ℝ} (hf : ∀ n, f (0, n) = 0) :
    HasSum (fun p : ℕ × ℕ => f (p.1 + 1, p.2)) a ↔ HasSum f a := by
  have hg : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1, p.2)) := by
    intro p q h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  have := hg.hasSum_iff (f := f) (a := a) (fun x hx => by
    obtain ⟨m, n⟩ := x
    rcases m with _ | m
    · exact hf n
    · exact absurd ⟨(m, n), rfl⟩ hx)
  exact this

lemma hasSum_shiftB {f : ℕ × ℕ → ℝ} {a : ℝ} (hf : ∀ m, f (m, 0) = 0) :
    HasSum (fun p : ℕ × ℕ => f (p.1, p.2 + 1)) a ↔ HasSum f a := by
  have hg : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2 + 1)) := by
    intro p q h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  have := hg.hasSum_iff (f := f) (a := a) (fun x hx => by
    obtain ⟨m, n⟩ := x
    rcases n with _ | n
    · exact hf m
    · exact absurd ⟨(m, n), rfl⟩ hx)
  exact this

lemma hasSum_shiftAB {f : ℕ × ℕ → ℝ} {a : ℝ} (hf : ∀ m n, m = 0 ∨ n = 0 → f (m, n) = 0) :
    HasSum (fun p : ℕ × ℕ => f (p.1 + 1, p.2 + 1)) a ↔ HasSum f a := by
  have hg : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) := by
    intro p q h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have := hg.hasSum_iff (f := f) (a := a) (fun x hx => by
    obtain ⟨m, n⟩ := x
    rcases m with _ | m
    · exact hf 0 n (Or.inl rfl)
    · rcases n with _ | n
      · exact hf (m + 1) 0 (Or.inr rfl)
      · exact absurd ⟨(m, n), rfl⟩ hx)
  exact this

lemma summable_shiftAB {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Summable (fun p : ℕ × ℕ => f (p.1 + 1, p.2 + 1)) := by
  have hg : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) := by
    intro p q h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  exact hf.comp_injective hg

lemma hasSum_congr' {f g : ℕ × ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (hfg : ∀ p, f p = g p)
    (hab : a = b) : HasSum g b := by
  have : f = g := funext hfg
  subst this; subst hab; exact h

lemma sandwich_tsum (t : ℝ) (ρ : TwoModeIdx → TwoModeIdx → ℂ) :
    eprTrace false t () () ρ = ∑' p : ℕ × ℕ, ENNReal.ofReal (Tc t ρ p.1 p.2).re := by
  unfold eprTrace traceSandwich
  rw [← E.tsum_eq]
  refine tsum_congr (fun p => ?_)
  show ENNReal.ofReal (eprOp false t () () (fun y => conj (eprOp false t () ()
    (fun x => conj (ρ y x)) (ix p.1 p.2))) (ix p.1 p.2)).re = _
  rw [T_eq]

lemma totalN_ix (m n : ℕ) : totalN (ix m n) = m + n := by
  simp [totalN, ix]

end S68

open S68 in
theorem solution (q t u v : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ρ : TwoModeIdx → TwoModeIdx → ℂ)
    (hρ : IsGaussian2 ρ 0 (Vq q + Nnoise t u v)) :
    eprTrace false t () () ρ = ENNReal.ofReal (dt t q) := by
  classical
  obtain ⟨hVs, hden, hmom, hgauss⟩ := hρ
  set V := Vq q + Nnoise t u v with hV
  -- the two quadratic forms
  set w0 : ℝ := ((1 + t ^ 2) * (1 + q ^ 2) - 4 * t * q) / (2 * (1 - q ^ 2)) with hw0
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hcs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hv1 : l1 t ⬝ᵥ (V *ᵥ l1 t) = w0 := by
    simp only [l1, hV, Vq, Nnoise, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul]
    simp
    rw [hcs, hw0]
    field_simp
    ring
  have hv2 : l2 t ⬝ᵥ (V *ᵥ l2 t) = w0 := by
    simp only [l2, hV, Vq, Nnoise, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul]
    simp
    rw [hcs, hw0]
    field_simp
    ring
  have hw0pos : 0 < w0 := by
    rw [hw0]
    apply div_pos _ (by linarith)
    have htq : t * q < 1 := by nlinarith
    have h1 : 0 < (1 - t * q) ^ 2 := pow_pos (by linarith) 2
    nlinarith [sq_nonneg (t - q)]
  -- second moments of Gaussian quadratures
  have hmom2 : ∀ ℓ : Fin 2 ⊕ Fin 2 → ℝ, 0 ≤ ℓ ⬝ᵥ (V *ᵥ ℓ) →
      traceOp ((linComb ℓ (Rpair () ()))^[2]) ρ = ((ℓ ⬝ᵥ (V *ᵥ ℓ) : ℝ) : ℂ) := by
    intro ℓ hℓ
    rw [hgauss ℓ 2, dotProduct_zero]
    congr 1
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0)
      (v := (ℓ ⬝ᵥ (V *ᵥ ℓ)).toNNReal)
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id, ProbabilityTheory.integral_id_gaussianReal, sub_zero] at hvar
    rw [hvar, Real.coe_toNNReal _ hℓ]
  -- the summands of the two traces
  set F1 : TwoModeIdx → ℂ := fun z => (linComb (l1 t) (Rpair () ()))^[2] (fun y => ρ y z) z
    with hF1def
  set F2 : TwoModeIdx → ℂ := fun z => (linComb (l2 t) (Rpair () ()))^[2] (fun y => ρ y z) z
    with hF2def
  have hF1 : HasSum F1 (w0 : ℂ) := by
    have h := hmom2 (l1 t) (hv1 ▸ hw0pos.le)
    rw [hv1] at h
    have ht : traceOp ((linComb (l1 t) (Rpair () ()))^[2]) ρ = ∑' z, F1 z := rfl
    have hsum : Summable F1 := by
      by_contra hns
      rw [ht, tsum_eq_zero_of_not_summable hns] at h
      exact hw0pos.ne' (by exact_mod_cast h.symm)
    rw [← h, ht]
    exact hsum.hasSum
  have hF2 : HasSum F2 (w0 : ℂ) := by
    have h := hmom2 (l2 t) (hv2 ▸ hw0pos.le)
    rw [hv2] at h
    have ht : traceOp ((linComb (l2 t) (Rpair () ()))^[2]) ρ = ∑' z, F2 z := rfl
    have hsum : Summable F2 := by
      by_contra hns
      rw [ht, tsum_eq_zero_of_not_summable hns] at h
      exact hw0pos.ne' (by exact_mod_cast h.symm)
    rw [← h, ht]
    exact hsum.hasSum
  have hS : HasSum (fun p : ℕ × ℕ => (F1 (E p) + F2 (E p)).re) (2 * w0) := by
    have h12 := hF1.add hF2
    have h12' := (E.hasSum_iff (f := fun z => F1 z + F2 z)).mpr h12
    have := h12'.mapL Complex.reCLM
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at this
    convert this using 1
    · funext p; simp [Complex.add_re]
    · ring
  -- diagonal and off-diagonal data
  set D : ℕ × ℕ → ℝ := fun p => (ρ (ix p.1 p.2) (ix p.1 p.2)).re with hDdef
  set K : ℕ × ℕ → ℝ := fun p => ((Real.sqrt ((p.1 : ℝ) + 1) : ℂ) *
    (Real.sqrt ((p.2 : ℝ) + 1) : ℂ) * ρ (ix (p.1 + 1) (p.2 + 1)) (ix p.1 p.2)).re with hKdef
  have hD0 : ∀ p, 0 ≤ D p := fun p => diag_nonneg hden _
  have hDsum : HasSum D 1 := by
    have h := hden.2
    exact (E.hasSum_iff (f := fun i => (ρ i i).re)).mpr h
  -- first moments
  have hmom1 : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + p.2) * D p) := by
    have h := hmom 1
    have hne : ∑' x, ENNReal.ofReal ((totalN x : ℝ) ^ 1 * (ρ x x).re) ≠ ⊤ := h.ne
    rw [← E.tsum_eq] at hne
    have hs : Summable (fun p : ℕ × ℕ =>
        ((totalN (E p) : ℝ) ^ 1 * (ρ (E p) (E p)).re).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    have := NNReal.summable_coe.mpr hs
    refine this.congr (fun p => ?_)
    rw [Real.coe_toNNReal _ (mul_nonneg (by positivity) (diag_nonneg hden _))]
    simp [E_apply, totalN_ix, D]
  have hmA : Summable (fun p : ℕ × ℕ => (p.1 : ℝ) * D p) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (Nat.cast_nonneg _) (hD0 p))
      (fun p => mul_le_mul_of_nonneg_right (by simp) (hD0 p)) hmom1
  have hmB : Summable (fun p : ℕ × ℕ => (p.2 : ℝ) * D p) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (Nat.cast_nonneg _) (hD0 p))
      (fun p => mul_le_mul_of_nonneg_right (by simp) (hD0 p)) hmom1
  set MA := ∑' p : ℕ × ℕ, (p.1 : ℝ) * D p with hMAdef
  set MB := ∑' p : ℕ × ℕ, (p.2 : ℝ) * D p with hMBdef
  have hMA : HasSum (fun p : ℕ × ℕ => (p.1 : ℝ) * D p) MA := hmA.hasSum
  have hMB : HasSum (fun p : ℕ × ℕ => (p.2 : ℝ) * D p) MB := hmB.hasSum
  -- the off-diagonal sum
  have hKb : ∀ p : ℕ × ℕ, ‖K p‖ ≤
      (((p.1 + 1 : ℕ) : ℝ) * D (p.1 + 1, p.2 + 1) + ((p.2 : ℝ) + 1) * D p) / 2 := by
    intro p
    have h := entry_bound hden (ix (p.1 + 1) (p.2 + 1)) (ix p.1 p.2) ((p.1 : ℝ) + 1)
      ((p.2 : ℝ) + 1) (by positivity) (by positivity)
    have e1 : ‖K p‖ ≤ Real.sqrt (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) *
        ‖ρ (ix (p.1 + 1) (p.2 + 1)) (ix p.1 p.2)‖ := by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_mul (by positivity)]
    have e2 : D (p.1 + 1, p.2 + 1) = (ρ (ix (p.1 + 1) (p.2 + 1)) (ix (p.1 + 1) (p.2 + 1))).re := rfl
    have e3 : D p = (ρ (ix p.1 p.2) (ix p.1 p.2)).re := rfl
    rw [e2, e3]
    push_cast
    linarith [h]
  have hK : Summable K := by
    have h1 : Summable (fun p : ℕ × ℕ => ((p.1 + 1 : ℕ) : ℝ) * D (p.1 + 1, p.2 + 1)) :=
      summable_shiftAB (f := fun p : ℕ × ℕ => (p.1 : ℝ) * D p) hmA
    have h2 : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * D p) :=
      (hmB.add hDsum.summable).congr (fun p => by ring)
    exact Summable.of_norm_bounded ((h1.add h2).div_const 2) hKb
  set κ := ∑' p, K p with hκdef
  have hκ : HasSum K κ := hK.hasSum
  set K' : ℕ × ℕ → ℝ := fun p => if p.1 = 0 ∨ p.2 = 0 then 0 else K (p.1 - 1, p.2 - 1)
    with hK'def
  have hK' : HasSum K' κ := by
    rw [← hasSum_shiftAB (f := K') (fun m n h => by simp [K', h])]
    simpa [K'] using hκ
  -- the explicit form of the two second moments
  have hSf : ∀ p : ℕ × ℕ, (F1 (E p) + F2 (E p)).re =
      (t ^ 2 * (2 * (p.1 : ℝ) + 1) + (2 * (p.2 : ℝ) + 1)) * D p - 2 * t * (K p + K' p) := by
    rintro ⟨m, n⟩
    have h := S_sum t (fun y => ρ y (ix m n)) m n
    simp only [hF1def, hF2def, E_apply]
    rw [h]
    have hc1 : ((t : ℂ) ^ 2 * (2 * (m : ℂ) + 1) + (2 * (n : ℂ) + 1)) =
        (((t ^ 2 * (2 * (m : ℝ) + 1) + (2 * (n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
    have hc2 : (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have hK'm : (if m = 0 ∨ n = 0 then (0 : ℂ) else
        (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * ρ (ix (m - 1) (n - 1)) (ix m n)).re =
        K' (m, n) := by
      rcases m with _ | m
      · simp [K']
      · rcases n with _ | n
        · simp [K']
        · simp only [Nat.succ_ne_zero, or_self, if_false, Nat.add_sub_cancel, K', K]
          rw [herm hden (ix (m + 1) (n + 1)) (ix m n)]
          push_cast
          rw [show (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
              conj (ρ (ix (m + 1) (n + 1)) (ix m n)) =
              conj ((Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
                ρ (ix (m + 1) (n + 1)) (ix m n)) by
            rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]]
          rw [Complex.conj_re]
    rw [hc1, hc2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re,
      hK'm]
  -- the explicit form of the sandwich
  have hTf : ∀ p : ℕ × ℕ, (Tc t ρ p.1 p.2).re = t ^ 2 * ((p.1 : ℝ) + 1) * D (p.1 + 1, p.2) +
      (if p.2 = 0 then 0 else (p.2 : ℝ) * D (p.1, p.2 - 1) - 2 * t * K (p.1, p.2 - 1)) := by
    rintro ⟨m, n⟩
    unfold Tc
    have hc1 : (t : ℂ) ^ 2 * ((m : ℂ) + 1) = ((t ^ 2 * ((m : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, Complex.add_re, Complex.re_ofReal_mul]
    rcases n with _ | n
    · simp [D]
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, D, K]
      rw [herm hden (ix (m + 1) (n + 1)) (ix m n)]
      have hc2 : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      have hc3 : (t : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ) =
          ((t * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc2, hc3, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re,
        Complex.conj_re]
      have hc4 : ((Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
          ρ (ix (m + 1) (n + 1)) (ix m n)).re = Real.sqrt ((m : ℝ) + 1) *
            Real.sqrt ((n : ℝ) + 1) * (ρ (ix (m + 1) (n + 1)) (ix m n)).re := by
        rw [show (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) =
          ((Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.re_ofReal_mul]
      rw [hc4]
      push_cast
      ring
  -- sums on the sandwich side
  have hT1 : HasSum (fun p : ℕ × ℕ => t ^ 2 * ((p.1 : ℝ) + 1) * D (p.1 + 1, p.2)) (t ^ 2 * MA) := by
    have h := (hasSum_shiftA (f := fun p : ℕ × ℕ => (p.1 : ℝ) * D p) (a := MA)
      (fun n => by simp)).mpr hMA
    refine hasSum_congr' (h.mul_left (t ^ 2)) (fun p => ?_) rfl
    push_cast; ring
  have hT2 : HasSum (fun p : ℕ × ℕ => if p.2 = 0 then 0 else (p.2 : ℝ) * D (p.1, p.2 - 1))
      (MB + 1) := by
    rw [← hasSum_shiftB (fun m => by simp)]
    refine hasSum_congr' (hMB.add hDsum) (fun p => ?_) rfl
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    push_cast; ring
  have hT3 : HasSum (fun p : ℕ × ℕ => if p.2 = 0 then 0 else K (p.1, p.2 - 1)) κ := by
    rw [← hasSum_shiftB (fun m => by simp)]
    simpa using hκ
  have hTsum : HasSum (fun p : ℕ × ℕ => (Tc t ρ p.1 p.2).re) (t ^ 2 * MA + (MB + 1) - 2 * t * κ) := by
    refine hasSum_congr' (hT1.add (hT2.sub (hT3.mul_left (2 * t)))) (fun p => ?_) (by ring)
    rw [hTf p]; split_ifs <;> ring
  -- sums on the moment side
  have hS2 : HasSum (fun p : ℕ × ℕ => (F1 (E p) + F2 (E p)).re)
      (t ^ 2 * (2 * MA + 1) + (2 * MB + 1) - 2 * t * (κ + κ)) := by
    have hA := (hMA.mul_left (2 * t ^ 2)).add (hDsum.mul_left (t ^ 2))
    have hB := (hMB.mul_left 2).add hDsum
    refine hasSum_congr' ((hA.add hB).sub ((hκ.add hK').mul_left (2 * t))) (fun p => ?_)
      (by ring)
    rw [hSf p]; ring
  have heq := hS.unique hS2
  have hval : t ^ 2 * MA + (MB + 1) - 2 * t * κ = dt t q := by
    unfold dt
    rw [hw0] at heq
    have hq2' : (1 - q ^ 2) ≠ 0 := hq2.ne'
    field_simp at heq ⊢
    nlinarith [heq]
  -- conclusion
  rw [sandwich_tsum t ρ]
  have h1 := ENNReal.ofReal_tsum_of_nonneg (f := fun p : ℕ × ℕ => (Tc t ρ p.1 p.2).re)
    (fun p => T_re_nonneg t ρ hden p.1 p.2) hTsum.summable
  rw [← h1, hTsum.tsum_eq, hval]
