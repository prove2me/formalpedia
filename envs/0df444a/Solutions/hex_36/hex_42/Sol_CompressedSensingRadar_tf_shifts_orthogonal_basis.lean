-- Prove2me | solution 1 for CompressedSensingRadar.tf_shifts_orthogonal_basis
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:43:04.725861+00:00
-- url     : https://prove2.me/submissions/9fe4c520-3156-412d-9a12-3482653585b6

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

open MeasureTheory ProbabilityTheory

namespace CompressedSensingRadar

theorem _root_.solution (N : ℕ) (hN : 0 < N) :
    (∀ i : Fin (N ^ 2), (tfShift N i).conjTranspose * tfShift N i = 1) ∧
    (∀ i i' : Fin (N ^ 2),
      frobIp N (tfShift N i) (tfShift N i') = if i = i' then (N : ℂ) else 0) ∧
    (∀ H : Matrix (Fin N) (Fin N) ℂ,
      H = tfSynth N (fun i => (N : ℂ)⁻¹ * frobIp N (tfShift N i) H)) ∧
    (∀ (s : Fin (N ^ 2) → ℂ) (f : Fin N → ℂ),
      (tfSynth N s).mulVec f = (gaborDict N f).mulVec s) := by
  classical
  have observation (s : Fin (N^2) → ℂ) (f : Fin N → ℂ) :
      (tfSynth N s).mulVec f = (gaborDict N f).mulVec s := by
    ext p
    rw [tfSynth, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  open Matrix Fin.NatCast in
  exact (by
    have g_shift1 (n : ℕ) (f : Fin (n+1) → ℂ) (p : Fin (n+1)) :
        (shiftMat (n+1) *ᵥ f) p = f (p - 1) := by
      simp only [mulVec, dotProduct, shiftMat]
      rw [Finset.sum_eq_single (p - 1)]
      · have : (p : ℕ) = (((p - 1 : Fin (n+1)) : ℕ) + 1) % (n+1) := by
          have h := congrArg Fin.val (sub_add_cancel p 1)
          rw [Fin.val_add] at h
          simp only [Fin.val_one', Nat.add_mod_mod] at h
          exact h.symm
        rw [if_pos this, one_mul]
      · intro q _ hq
        rw [if_neg, zero_mul]
        intro h
        apply hq
        have : p = q + 1 := by
          ext; rw [Fin.val_add]; simpa [Fin.val_one', Nat.add_mod_mod] using h
        rw [this, add_sub_cancel_right]
      · simp

    have g_shift (n : ℕ) (s : ℕ) (f : Fin (n+1) → ℂ) (p : Fin (n+1)) :
        (shiftMat (n+1) ^ s *ᵥ f) p = f (p - (s : Fin (n+1))) := by
      induction s generalizing f with
      | zero => simp
      | succ s ih =>
        rw [pow_succ, ← mulVec_mulVec, ih, g_shift1]
        congr 1; rw [Nat.cast_succ, sub_sub]

    have g_entry (n : ℕ) (f : Fin (n+1) → ℂ) (p : Fin (n+1)) (i : Fin ((n+1)^2)) :
        gaborDict (n+1) f p i =
          (omega (n+1) ^ (p : ℕ)) ^ ((i : ℕ) % (n+1)) * f (p - (((i : ℕ) / (n+1) : ℕ) : Fin (n+1))) := by
      simp only [gaborDict, tfShift, modMat, ← mulVec_mulVec, diagonal_pow, mulVec_diagonal, g_shift]
      simp [Pi.pow_apply]

    have g_prim (n : ℕ) : IsPrimitiveRoot (omega (n+1)) (n+1) := by
      unfold omega; exact_mod_cast Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)

    have g_normω (n : ℕ) (a : ℕ) : ‖omega (n+1) ^ a‖ = 1 := by
      rw [norm_pow, (g_prim n).norm'_eq_one (Nat.succ_ne_zero n), one_pow]

    have g_geo (n : ℕ) (p q : Fin (n+1)) :
        ∑ a : Fin (n+1), (omega (n+1) ^ (p : ℕ)) ^ (a : ℕ) * star ((omega (n+1) ^ (q : ℕ)) ^ (a : ℕ)) =
          if p = q then ((n+1 : ℕ) : ℂ) else 0 := by
      set ω := omega (n+1) with hω
      have hω0 : ω ≠ 0 := by
        intro h; have := g_normω n 1; rw [pow_one, ← hω, h, norm_zero] at this; exact zero_ne_one this
      set ζ := ω ^ (p : ℕ) * (ω ^ (q : ℕ))⁻¹ with hζ
      have hterm : ∀ a : ℕ, (ω ^ (p : ℕ)) ^ a * star ((ω ^ (q : ℕ)) ^ a) = ζ ^ a := by
        intro a
        have h1 : star ((ω ^ (q : ℕ)) ^ a) = ((ω ^ (q : ℕ)) ^ a)⁻¹ := by
          rw [Complex.inv_eq_conj]
          · rfl
          · rw [← pow_mul]; exact g_normω n _
        rw [h1, hζ, mul_pow, inv_pow]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun a => ζ ^ a) (n+1)]
      split_ifs with hpq
      · subst hpq
        have : ζ = 1 := by rw [hζ, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
        simp [this]
      · have hne : ζ ≠ 1 := by
          intro h
          rw [hζ, mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h
          exact hpq (Fin.ext ((g_prim n).pow_inj p.isLt q.isLt h))
        have hpow : ζ ^ (n+1) = 1 := by
          rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (p : ℕ), mul_comm (q : ℕ),
            pow_mul, pow_mul, (g_prim n).pow_eq_one, one_pow, one_pow, inv_one, mul_one]
        rw [geom_sum_eq hne, hpow, sub_self, zero_div]

    obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
    let tr (i : Fin ((n+1)^2)) : Fin (n+1) := ((i.val / (n+1) : ℕ) : Fin (n+1))
    let fr (i : Fin ((n+1)^2)) : Fin (n+1) := ⟨i.val % (n+1), Nat.mod_lt _ (by omega)⟩
    let w (a p : Fin (n+1)) := (omega (n+1) ^ a.val) ^ p.val
    have entry (i : Fin ((n+1)^2)) (p q : Fin (n+1)) :
        tfShift (n+1) i p q = if q = p - tr i then w (fr i) p else 0 := by
      have h := g_entry n (Pi.single q 1) p i
      rw [gaborDict, mulVec_single_one] at h
      simp only [Matrix.col_apply, Pi.single_apply] at h
      rw [h]
      change _ = if q = p - tr i then (omega (n+1) ^ (i.val % (n+1))) ^ p.val else 0
      by_cases e : q = p - tr i
      · subst q; simp [tr, ← pow_mul, Nat.mul_comm]
      · have e' := Ne.symm e
        simp [tr] at e e'
        simp [e, e', tr]
    have selfw (a p : Fin (n+1)) : star (w a p) * w a p = 1 := by
      have h : ‖w a p‖ = 1 := by dsimp [w]; rw [← pow_mul]; exact g_normω n _
      rw [mul_comm, Complex.star_def, Complex.mul_conj', h]; norm_num
    have unit (i : Fin ((n+1)^2)) : (tfShift (n+1) i).conjTranspose * tfShift (n+1) i = 1 := by
      ext q r
      rw [mul_apply, one_apply]
      simp only [conjTranspose_apply, entry]
      rw [Finset.sum_eq_single (q + tr i)]
      · by_cases h : q = r
        · subst r; simpa only [add_sub_cancel_right, if_pos rfl, if_true] using selfw (fr i) (q + tr i)
        · simp [h, Ne.symm h]
      · intro p _ hp
        have hq : q ≠ p - tr i := fun e => hp (by rw [e, sub_add_cancel])
        simp [hq]
      · simp
    have orth (i j : Fin ((n+1)^2)) : frobIp (n+1) (tfShift (n+1) i) (tfShift (n+1) j) =
        if i = j then ((n+1 : ℕ) : ℂ) else 0 := by
      by_cases hij : i = j
      · subst j; simp [frobIp, unit]
      rw [if_neg hij]
      unfold frobIp Matrix.trace
      simp only [diag_apply, mul_apply, conjTranspose_apply, entry]
      rw [Finset.sum_comm]
      have row (p : Fin (n+1)) : (∑ q : Fin (n+1),
          star (if q = p - tr i then w (fr i) p else 0) *
            (if q = p - tr j then w (fr j) p else 0)) =
          if tr i = tr j then w (fr j) p * star (w (fr i) p) else 0 := by
        rw [Finset.sum_eq_single (p - tr i)]
        · simp [mul_comm]
        · intro q _ h; simp [h]
        · simp
      simp_rw [row]
      by_cases ht : tr i = tr j
      · simp only [ht, if_true]
        have hf : fr j ≠ fr i := by
          intro he
          have hi : i.val / (n+1) < n+1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [sq] using i.isLt)
          have hj : j.val / (n+1) < n+1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [sq] using j.isLt)
          have hd := congrArg Fin.val ht
          simp [tr, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hd
          have hm := congrArg Fin.val he
          change j.val % (n+1) = i.val % (n+1) at hm
          apply hij; apply Fin.ext
          exact (Nat.mod_add_div i.val (n+1)).symm.trans (by rw [← hm, hd, Nat.mod_add_div])
        exact (g_geo n (fr j) (fr i)).trans (if_neg hf)
      · simp [ht]
    refine ⟨unit, orth, ?_, observation⟩
    let L : (Fin ((n+1)^2) → ℂ) →ₗ[ℂ] Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      { toFun := tfSynth (n+1)
        map_add' := by intro x y; simp [tfSynth, add_smul, Finset.sum_add_distrib]
        map_smul' := by intro c x; simp [tfSynth, Finset.smul_sum, smul_smul] }
    have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have coef (x : Fin ((n+1)^2) → ℂ) (i : Fin ((n+1)^2)) :
        ((n+1 : ℕ) : ℂ)⁻¹ * frobIp (n+1) (tfShift (n+1) i) (L x) = x i := by
      change _ * ((tfShift (n+1) i).conjTranspose * ∑ j, x j • tfShift (n+1) j).trace = _
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
      change _ * (∑ j, x j * frobIp (n+1) (tfShift (n+1) i) (tfShift (n+1) j)) = _
      simp [orth, mul_ite, mul_left_comm, -Nat.cast_add, hn]
    have hinj : Function.Injective L := by
      intro x y e; funext i; rw [← coef x i, e, coef]
    have hdim : Module.finrank ℂ (Fin ((n+1)^2) → ℂ) =
        Module.finrank ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by simp [sq, Module.finrank_matrix]
    intro H
    obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj H
    simp_rw [coef]; rfl)

end CompressedSensingRadar
