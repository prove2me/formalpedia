-- Prove2me | solution 1 for CompressedSensingRadar.alltop_properties
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:49:17.394402+00:00
-- url     : https://prove2.me/submissions/597dd5c7-7ecd-4631-b610-7cb6f9e746d7

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

open MeasureTheory ProbabilityTheory

namespace CompressedSensingRadar

theorem _root_.solution (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N) :
    norm2 (alltop N) = 1 ∧
    (∀ k j j' : Fin N,
      ‖ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k j')‖ = if j = j' then 1 else 0) ∧
    (∀ k k' : Fin N, k ≠ k' → ∀ j j' : Fin N,
      ‖ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k' j')‖ = 1 / Real.sqrt N) ∧
    coherence (gaborDict N (alltop N)) = 1 / Real.sqrt N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN.pos
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hn
  have modulus (n : Fin N) : ‖alltop N n‖ = (Real.sqrt N)⁻¹ := by
    have phase : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℕ)^3 : ℂ) / N =
        ((2 * Real.pi * (n : ℝ)^3 / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [alltop, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have normalized : norm2 (alltop N) = 1 := by
    rw [norm2, Real.sqrt_eq_one]
    simp_rw [modulus, inv_pow, Real.sq_sqrt hn.le]
    simp [hn.ne']
  letI : Fact N.Prime := ⟨hN⟩
  letI : NeZero N := ⟨hN.ne_zero⟩
  let χ := ZMod.stdAddChar (N := N)
  have neg (x : ZMod N) : star (χ x) = χ (-x) := by
    rw [χ.map_neg_eq_inv, Complex.inv_eq_conj]
    · rfl
    · exact Circle.norm_coe _
  have linear (t : ZMod N) : ∑ i, χ (t*i) = if t=0 then (N:ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
  have quad (a b c : ZMod N) (ha : a ≠ 0) : ‖∑ p, χ (a*p^2+b*p+c)‖ = Real.sqrt N := by
    let F (p : ZMod N) := a*p^2+b*p+c
    let z := ∑ p, χ (F p)
    have htwo : (2 : ZMod N) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using hz)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have energy : star z * z = (N : ℂ) := calc
      star z * z = ∑ q : ZMod N, ∑ p : ZMod N, χ (-F q + F p) := by
        simp [z, Finset.sum_mul, Finset.mul_sum, star_sum, neg, χ.map_add_eq_mul]
        exact Finset.sum_comm
      _ = ∑ q : ZMod N, ∑ d : ZMod N, χ (-F q + F (d+q)) := by
        apply Finset.sum_congr rfl
        intro q _
        exact (Equiv.sum_comp (Equiv.addRight q) (fun p => χ (-F q + F p))).symm
      _ = ∑ d : ZMod N, χ (a*d^2+b*d) * (∑ q, χ ((2*a*d)*q)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [← χ.map_add_eq_mul]; congr 1; dsimp [F]; ring
      _ = N := by simp [linear, mul_eq_zero, htwo, ha, mul_ite]
    have hsq : ‖z‖^2 = (N : ℝ) := by
      apply Complex.ofReal_injective
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      exact_mod_cast energy
    exact (Real.sqrt_sq (norm_nonneg z)).symm.trans (congrArg Real.sqrt hsq)
  let E := ZMod.finEquiv N
  have eval (m : ℕ) : χ (m : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * m / N) := by
    simpa [χ] using ZMod.stdAddChar_coe (N := N) (m : ℤ)
  have castE (p : Fin N) : E p = (p.val : ZMod N) := by
    have key (m : ℕ) [NeZero m] (q : Fin m) : ZMod.finEquiv m q = (q.val : ZMod m) := by
      cases m with
      | zero => exact Fin.elim0 q
      | succ m => exact (Fin.cast_val_eq_self q).symm
    exact key N p
  let A : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹
  have atomPhase (k j p : Fin N) : blockAtom N (alltop N) k j p =
      A * χ ((E p + E k)^3 + E p * E j) := by
    rw [χ.map_add_eq_mul, ← map_add, castE, castE, castE, ← Nat.cast_pow, ← Nat.cast_mul,
      eval, eval]
    simp only [blockAtom, alltop, omega, A, ← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_mul]
    rw [mul_assoc]
    congr 2
    congr 1
    ring
  have pref : star A * A = ((N : ℂ)⁻¹) := by
    have hsq : ((Real.sqrt N : ℝ) : ℂ)^2 = N := by exact_mod_cast Real.sq_sqrt hn.le
    simp [A, Complex.star_def, ← mul_inv, ← sq, hsq]
  have innerSum (k j k' j' : Fin N) :
      ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k' j') =
      (N : ℂ)⁻¹ * ∑ p : ZMod N, χ (((p + E k')^3+p*E j')-((p+E k)^3+p*E j)) := by
    rw [← Equiv.sum_comp E.toEquiv, Finset.mul_sum]
    unfold ip
    apply Finset.sum_congr rfl
    intro p _
    let u := (E p + E k)^3 + E p * E j
    let v := (E p + E k')^3 + E p * E j'
    rw [atomPhase, atomPhase]
    change star (A * χ u) * (A * χ v) = _ * χ (v - u)
    rw [star_mul', neg, sub_eq_add_neg, χ.map_add_eq_mul v (-u), ← pref]
    ring
  have same (k j j' : Fin N) :
      ‖ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k j')‖ = if j=j' then 1 else 0 := by
    rw [innerSum]
    simp_rw [show ∀ p : ZMod N, ((p + E k)^3+p*E j')-((p+E k)^3+p*E j) =
      (E j' - E j)*p from fun p => by ring, linear]
    by_cases h : j = j'
    · subst j'; simp [hN.ne_zero]
    · simp [sub_ne_zero.mpr (E.injective.ne (Ne.symm h)), h]
  have diff (k k' : Fin N) (hk : k ≠ k') (j j' : Fin N) :
      ‖ip (blockAtom N (alltop N) k j) (blockAtom N (alltop N) k' j')‖ = 1 / Real.sqrt N := by
    have h3 : (3 : ZMod N) ≠ 0 := by
      intro hz
      have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 N).mp (by simpa using hz))
      omega
    have poly (p : ZMod N) : ((p + E k')^3+p*E j')-((p+E k)^3+p*E j) =
      (3*(E k'-E k))*p^2 + (3*(E k'^2-E k^2)+E j'-E j)*p + (E k'^3-E k^3) := by ring
    rw [innerSum, norm_mul]
    simp_rw [poly]
    rw [quad _ _ _ (mul_ne_zero h3 (sub_ne_zero.mpr (E.injective.ne hk.symm))), norm_inv, Complex.norm_natCast]
    field_simp; nlinarith [Real.sq_sqrt hn.le]
  refine ⟨normalized, same, diff, ?_⟩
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

    obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
    let e : Fin (n+1) × Fin (n+1) ≃ Fin ((n+1)^2) := finProdFinEquiv.trans (finCongr (sq (n+1)).symm)
    have hev : ∀ x, ((e x : Fin ((n+1)^2)) : ℕ) = x.2 + (n+1) * x.1 := fun x => by
      simp [e, finProdFinEquiv_apply_val]
    have hmod : ∀ x, ((e x : Fin ((n+1)^2)) : ℕ) % (n+1) = x.2 := fun x => by
      rw [hev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
    have hdiv : ∀ x, ((e x : Fin ((n+1)^2)) : ℕ) / (n+1) = x.1 := fun x => by
      rw [hev, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt x.2.isLt, zero_add]
    let D := gaborDict (n+1) (alltop (n+1))
    have col (x : Fin (n+1) × Fin (n+1)) : atom D (e x) = blockAtom (n+1) (alltop (n+1)) (-x.1) x.2 := by
      funext p
      simp [D, atom, g_entry, blockAtom, hmod, hdiv, ← pow_mul, sub_eq_add_neg, mul_comm]
    have pair (i j : Fin ((n+1)^2)) (hij : i ≠ j) : ‖ip (atom D i) (atom D j)‖ ≤ 1 / Real.sqrt (n+1 : ℕ) := by
      obtain ⟨x,rfl⟩ := e.surjective i
      obtain ⟨y,rfl⟩ := e.surjective j
      rw [col,col]
      by_cases h : x.1 = y.1
      · have h' : x.2 ≠ y.2 := fun hh => hij (congrArg e (Prod.ext h hh))
        rw [h, same, if_neg h']; positivity
      · exact (diff _ _ (neg_injective.ne h) _ _).le
    apply le_antisymm
    · unfold coherence
      exact Real.iSup_le (fun i => Real.iSup_le (fun j => Real.iSup_le (pair i j) (by positivity)) (by positivity)) (by positivity)
    · let a : Fin (n+1) × Fin (n+1) := (0,0)
      let b : Fin (n+1) × Fin (n+1) := (⟨1, by omega⟩,0)
      have hab : a.1 ≠ b.1 := by intro hh; have := congrArg Fin.val hh; simp [a,b] at this
      have hne : e a ≠ e b := fun hh => hab (congrArg Prod.fst (e.injective hh))
      have hp := diff (-a.1) (-b.1) (neg_injective.ne hab) a.2 b.2
      rw [← col a, ← col b] at hp
      rw [← hp]
      unfold coherence
      apply le_ciSup_of_le (Set.finite_range _).bddAbove (e a)
      apply le_ciSup_of_le (Set.finite_range _).bddAbove (e b)
      exact le_ciSup (f := fun (_ : e a ≠ e b) => ‖ip (atom D (e a)) (atom D (e b))‖) (Set.finite_range _).bddAbove hne)

end CompressedSensingRadar
