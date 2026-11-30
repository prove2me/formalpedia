-- Prove2me | solution 1 for CompressedSensingRadar.matrix_recovery_guaranteed
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:51:00.624563+00:00
-- url     : https://prove2.me/submissions/1dca295c-0ebb-4d4b-aedf-58aad3c2ae80

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

open MeasureTheory ProbabilityTheory

namespace CompressedSensingRadar

theorem _root_.solution (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N) (K : ℕ)
    (s : Fin (N ^ 2) → ℂ) (hs : IsSparse K s) (hK : (K : ℝ) < (Real.sqrt N + 1) / 2) :
    BPRecovers (gaborDict N (alltop N)) ((tfSynth N s).mulVec (alltop N)) s ∧
    OMPRecovers (gaborDict N (alltop N)) ((tfSynth N s).mulVec (alltop N)) s := by
  classical
  have observation (s : Fin (N^2) → ℂ) (f : Fin N → ℂ) :
      (tfSynth N s).mulVec f = (gaborDict N f).mulVec s := by
    ext p
    rw [tfSynth, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [observation]
  obtain ⟨hu,hc⟩ := geometry N hN h5
  refine (recovery _ hu K ?_ s hs).2
  rw [hc]
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN.pos)
  field_simp
  linarith
where
  geometry (N : ℕ) (hN : N.Prime) (h5 : 5 ≤ N) : HasUnitAtoms (gaborDict N (alltop N)) ∧ coherence (gaborDict N (alltop N)) = 1 / Real.sqrt N := by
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
      constructor
      · intro i
        obtain ⟨x,rfl⟩ := e.surjective i
        change norm2 (atom D (e x)) = 1
        rw [col]
        unfold norm2
        have wnorm : ‖omega (n+1)‖ = 1 :=
          (show IsPrimitiveRoot (omega (n+1)) (n+1) from by
            unfold omega; exact_mod_cast Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)).norm'_eq_one (Nat.succ_ne_zero n)
        simp only [blockAtom,norm_mul,norm_pow,wnorm,one_pow,mul_one,modulus]
        rw [Real.sqrt_eq_one, inv_pow, Real.sq_sqrt hn.le]
        simp [show (n:ℝ)+1 ≠ 0 by positivity]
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
  recovery {n M : ℕ} (Φ : Matrix (Fin n) (Fin M) ℂ) (hΦ : HasUnitAtoms Φ)
      (K : ℕ) (hK : 2 * (K : ℝ) * coherence Φ < 1 + coherence Φ)
      (s : Fin M → ℂ) (hs : IsSparse K s) :
      (∀ s' : Fin M → ℂ, Φ.mulVec s' = Φ.mulVec s → s' ≠ s → suppCard s < suppCard s') ∧
      BPRecovers Φ (Φ.mulVec s) s ∧ OMPRecovers Φ (Φ.mulVec s) s := by
    classical
    have hb3 : ∀ i i' : Fin M, BddAbove (Set.range fun (_ : i ≠ i') => ‖ip (atom Φ i) (atom Φ i')‖) :=
      fun i i' => ⟨‖ip (atom Φ i) (atom Φ i')‖, by rintro _ ⟨_, rfl⟩; rfl⟩
    have hb2 : ∀ i : Fin M, BddAbove (Set.range fun i' => ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
      fun _ => (Set.finite_range _).bddAbove
    have hb1 : BddAbove (Set.range fun i : Fin M => ⨆ i', ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
      (Set.finite_range _).bddAbove
    have hμ_le : ∀ i i' : Fin M, i ≠ i' → ‖ip (atom Φ i) (atom Φ i')‖ ≤ coherence Φ := by
      intro i i' hne
      unfold coherence
      refine le_ciSup_of_le hb1 i ?_
      refine le_ciSup_of_le (hb2 i) i' ?_
      exact le_ciSup (hb3 i i') hne
    have hip_self : ∀ i : Fin M, ip (atom Φ i) (atom Φ i) = 1 := fun i => by
      have h1 : Real.sqrt (∑ n, ‖atom Φ i n‖ ^ 2) = 1 := hΦ i
      have h2 : ∑ n, ‖atom Φ i n‖ ^ 2 = 1 := by
        have hnonneg : 0 ≤ ∑ n, ‖atom Φ i n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [Real.sq_sqrt hnonneg]
      unfold ip
      have h3 : ∀ n, star (atom Φ i n) * atom Φ i n = ((‖atom Φ i n‖ ^ 2 : ℝ) : ℂ) := fun n => by
        rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      simp_rw [h3]
      rw [← Complex.ofReal_one, ← h2]
      push_cast
      rfl
    have gram_error (h : Fin M → ℂ) (i : Fin M) :
        ‖ip (atom Φ i) (Φ.mulVec h) - h i‖ ≤ coherence Φ * (norm1 h - ‖h i‖) := by
      have hip_mulVec : ∀ i : Fin M,
          ip (atom Φ i) (Φ.mulVec h) = ∑ j : Fin M, h j * ip (atom Φ i) (atom Φ j) := fun i => by
        unfold ip atom Matrix.mulVec dotProduct
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      have h_split : ip (atom Φ i) (Φ.mulVec h) =
          h i + ∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j) := by
        rw [hip_mulVec i, ← Finset.add_sum_erase Finset.univ
          (fun j => h j * ip (atom Φ i) (atom Φ j)) (Finset.mem_univ i), hip_self i, mul_one]
      have h_erase_bound : ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖ ≤
          coherence Φ * (norm1 h - ‖h i‖) := by
        have h_sum_erase : ‖h i‖ + ∑ j ∈ Finset.univ.erase i, ‖h j‖ = norm1 h :=
          Finset.add_sum_erase Finset.univ (fun j => ‖h j‖) (Finset.mem_univ i)
        calc ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j * ip (atom Φ i) (atom Φ j)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j‖ * coherence Φ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (hμ_le i j (Ne.symm (Finset.ne_of_mem_erase hj))) (norm_nonneg _)
          _ = (∑ j ∈ Finset.univ.erase i, ‖h j‖) * coherence Φ := (Finset.sum_mul _ _ _).symm
          _ = coherence Φ * (norm1 h - ‖h i‖) := by rw [← h_sum_erase]; ring
      simpa only [h_split,add_sub_cancel_left] using h_erase_bound
    have null_bound (h : Fin M → ℂ) (hz : Φ.mulVec h = 0) (i : Fin M) :
        (1 + coherence Φ) * ‖h i‖ ≤ coherence Φ * norm1 h := by
      have e := gram_error h i
      simp only [hz, ip, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub,norm_neg] at e
      linarith only [e]
    let support (x : Fin M → ℂ) : Finset (Fin M) := {i | x i ≠ 0}.toFinset
    have card (x : Fin M → ℂ) : (support x).card = suppCard x :=
      (Set.ncard_eq_toFinset_card' _).symm
    have nonneg : 0 ≤ coherence Φ := by
      unfold coherence
      exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
    have positive (x : Fin M → ℂ) (hx : x ≠ s) : 0 < norm1 (s - x) := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ s i := by by_contra! h; exact hx (funext h)
      apply Finset.sum_pos' (fun _ _ => norm_nonneg _)
      exact ⟨i, Finset.mem_univ _, norm_pos_iff.mpr (sub_ne_zero.mpr hi.symm)⟩
    have mass (x : Fin M → ℂ) (he : Φ.mulVec x = Φ.mulVec s) (U : Finset (Fin M)) :
        (1 + coherence Φ) * ∑ i ∈ U, ‖(s-x) i‖ ≤ U.card * (coherence Φ * norm1 (s-x)) := by
      have hz : Φ.mulVec (s-x) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
      rw [Finset.mul_sum]
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
        (fun i (_ : i ∈ U) => null_bound (s-x) hz i)
    have small : ∀ x, Φ.mulVec x = Φ.mulVec s → x ≠ s → suppCard s < suppCard x := by
      intro x he hx
      by_contra! hcard
      let U := support s ∪ support x
      have hc : U.card ≤ 2*K := (Finset.card_union_le _ _).trans (by rw [card, card]; unfold IsSparse at hs; omega)
      have m := mass x he U
      have hu : ∑ i ∈ U, ‖(s-x) i‖ = norm1 (s-x) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp [U,support] at hi
        simp [Pi.sub_apply, hi.1, hi.2]
      rw [hu] at m
      have hc' : (U.card : ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast hc
      have hpos := positive x hx
      have hle := mul_le_mul_of_nonneg_right hc' (mul_nonneg nonneg hpos.le)
      linarith only [m, hle, mul_lt_mul_of_pos_right hK hpos]
    have strict (x : Fin M → ℂ) (he : Φ.mulVec x = Φ.mulVec s) (hx : x ≠ s) : norm1 s < norm1 x := by
      by_contra! hle
      let S := support s
      have cone : norm1 (s-x) ≤ 2 * ∑ i ∈ S, ‖(s-x) i‖ := by
        have a := Finset.sum_add_sum_compl S (fun i => ‖s i‖)
        have b := Finset.sum_add_sum_compl S (fun i => ‖x i‖)
        have d := Finset.sum_add_sum_compl S (fun i => ‖(s-x) i‖)
        have van (i) (hi : i ∈ Sᶜ) : s i = 0 := by simpa [S,support] using Finset.mem_compl.mp hi
        have az : ∑ i ∈ Sᶜ, ‖s i‖ = 0 := Finset.sum_eq_zero fun i hi => by simp [van i hi]
        have dz : ∑ i ∈ Sᶜ, ‖(s-x) i‖ = ∑ i ∈ Sᶜ, ‖x i‖ := Finset.sum_congr rfl fun i hi => by simp [Pi.sub_apply,van i hi]
        have tri : ∑ i ∈ S, ‖s i‖ ≤ ∑ i ∈ S, ‖x i‖ + ∑ i ∈ S, ‖(s-x) i‖ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => by simpa [Pi.sub_apply] using norm_add_le (x i) (s i-x i)
        unfold norm1 at *
        linarith only [a,b,d,az,dz,tri,hle]
      have hpos := positive x hx
      have hc : (S.card : ℝ) ≤ K := by exact_mod_cast (show S.card ≤ K by rw [show S = support s from rfl, card]; exact hs)
      have m := mass x he S
      have u := mul_le_mul_of_nonneg_left cone (by linarith : 0 ≤ 1+coherence Φ)
      have v := mul_le_mul_of_nonneg_right hc (mul_nonneg nonneg hpos.le)
      linarith only [m,u,v,mul_lt_mul_of_pos_right hK hpos]
    refine ⟨small, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        by_contra hx
        exact (not_lt_of_ge (h.2 s rfl)) (strict x h.1 hx)
      · rintro rfl
        refine ⟨rfl, fun y hy => ?_⟩
        by_cases e : y = x
        · simp [e]
        · exact (strict y hy e).le
    · intro lam x run
      let U (k : ℕ) := (Finset.range k).image lam
      have umem (k i) : i ∈ U k ↔ ∃ l < k, lam l = i := by simp [U]
      have us (k) : U (k+1) = insert (lam k) (U k) := by simp [U,Finset.range_add_one]
      have xsupp (k) (hk : k ≤ suppCard s) (i) (hi : i ∉ U k) : x k i = 0 := by
        cases k with
        | zero => simp [run.1]
        | succ k =>
          apply (run.2 k (by omega)).2.1
          intro l hl e
          exact hi ((umem _ _).2 ⟨l,by omega,e⟩)
      have ls (k) (hk : k < suppCard s) (z : Fin M → ℂ) (hz : ∀ i, i ∉ U (k+1) → z i = 0) :
          norm2 (Φ.mulVec s - Φ.mulVec (x (k+1))) ≤ norm2 (Φ.mulVec s - Φ.mulVec z) := by
        apply (run.2 k hk).2.2
        intro i hi
        exact hz i fun e => by obtain ⟨l,hl,rfl⟩ := (umem _ _).1 e; exact hi l (by omega) rfl
      have orth (k) (hk : k ≤ suppCard s) (i) (hi : i ∈ U k) :
          ip (atom Φ i) (Φ.mulVec s - Φ.mulVec (x k)) = 0 := by
        cases k with
        | zero => simp [U] at hi
        | succ k =>
          let V := EuclideanSpace ℂ (Fin n)
          let imageS : Submodule ℂ V :=
            { carrier := {v | ∃ z : Fin M → ℂ, (∀ j, j ∉ U (k+1) → z j = 0) ∧ WithLp.toLp 2 (Φ.mulVec z) = v}
              zero_mem' := ⟨0, by simp, by simp⟩
              add_mem' := by rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩; exact ⟨z+w, fun j hj => by simp [hz j hj,hw j hj], by simp [Matrix.mulVec_add]⟩
              smul_mem' := by rintro c _ ⟨z,hz,rfl⟩; exact ⟨c • z, fun j hj => by simp [hz j hj], by simp [Matrix.mulVec_smul]⟩ }
          let y : V := WithLp.toLp 2 (Φ.mulVec s)
          let fit : V := WithLp.toLp 2 (Φ.mulVec (x (k+1)))
          have hv : fit ∈ imageS := ⟨_,xsupp _ hk,rfl⟩
          have normid (z : Fin n → ℂ) : norm2 z = ‖WithLp.toLp 2 z‖ := by rw [EuclideanSpace.norm_eq]; rfl
          have minim : ∀ w : imageS, ‖y-fit‖ ≤ ‖y-(w:V)‖ := by
            rintro ⟨_,z,hz,rfl⟩
            simpa only [normid,WithLp.toLp_sub,y,fit] using ls k (by omega) z hz
          have mineq : ‖y-fit‖ = ⨅ w : imageS, ‖y-(w:V)‖ := le_antisymm (le_ciInf minim)
            (ciInf_le (f := fun w : imageS => ‖y - (w:V)‖) ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ ⟨fit,hv⟩)
          have hat : WithLp.toLp 2 (atom Φ i) ∈ imageS := by
            refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
            · have hji : j ≠ i := fun hh => hj (hh ▸ hi)
              simp [Pi.single_apply,hji,Ne.symm hji]
            · rw [Matrix.mulVec_single_one]; rfl
          have hzero := (imageS.norm_eq_iInf_iff_inner_eq_zero hv).mp mineq _ hat
          have hr : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (WithLp.toLp 2 (atom Φ i)) (y - fit) = 0 := by
            rw [← inner_conj_symm, hzero, map_zero]
          change @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (WithLp.toLp 2 (atom Φ i)) (WithLp.toLp 2 (Φ.mulVec s - Φ.mulVec (x (k+1)))) = 0 at hr
          simpa [EuclideanSpace.inner_toLp_toLp, ip, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_comm] using hr
      have progress (k : ℕ) (hk : k ≤ suppCard s) : U k ⊆ support s ∧ (U k).card = k := by
        induction k with
        | zero => simp [U]
        | succ k ih =>
          have hk' : k < suppCard s := by omega
          obtain ⟨hsub,hcard⟩ := ih hk'.le
          let h := s - x k
          have outside (i) (hi : i ∉ support s) : h i = 0 := by
            have hv : s i = 0 := by simpa [support] using hi
            simp [h,Pi.sub_apply,hv,xsupp k hk'.le i (fun hu => hi (hsub hu))]
          have hx : x k ≠ s := by
            intro heq
            have sub : support s ⊆ U k := by
              intro i hi
              by_contra! hn
              have hh := xsupp k hk'.le i hn
              rw [heq] at hh
              simpa [support,hh] using hi
            have hc := Finset.card_le_card sub
            rw [card,hcard] at hc
            omega
          have hpos : 0 < norm1 h := positive _ hx
          have ne : (support s).Nonempty := Finset.card_pos.mp (by rw [card]; omega)
          obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (support s) (fun i => ‖h i‖) ne
          have sumS : ∑ i ∈ support s, ‖h i‖ = norm1 h := by
            exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [outside i hi]
          have up : norm1 h ≤ K * ‖h j‖ := calc
            norm1 h = ∑ i ∈ support s, ‖h i‖ := sumS.symm
            _ ≤ ∑ _i ∈ support s, ‖h j‖ := Finset.sum_le_sum hm
            _ ≤ K * ‖h j‖ := by
              simp only [Finset.sum_const,nsmul_eq_mul,card]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show suppCard s ≤ K from hs) : (suppCard s : ℝ) ≤ K) (norm_nonneg _)
          have hjpos : 0 < ‖h j‖ := by by_contra! hn; have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K (α:=ℝ)) hn; linarith
          let corr i := ip (atom Φ i) (Φ.mulVec h)
          have residual : Φ.mulVec h = Φ.mulVec s - Φ.mulVec (x k) := Matrix.mulVec_sub _ _ _
          have lower : coherence Φ * norm1 h < ‖corr j‖ := by
            have tri := norm_sub_le (corr j) (corr j - h j)
            rw [sub_sub_cancel] at tri
            have err := gram_error h j
            change ‖corr j - h j‖ ≤ _ at err
            have u := mul_le_mul_of_nonneg_left up nonneg
            linarith only [tri,err,u,mul_lt_mul_of_pos_right hK hjpos]
          have maxc : ‖corr j‖ ≤ ‖corr (lam k)‖ := by simpa only [corr,residual] using (run.2 k hk').1 j
          have good : lam k ∈ support s := by
            by_contra hn
            have err := gram_error h (lam k)
            rw [outside _ hn,sub_zero,norm_zero,sub_zero] at err
            exact (lower.trans_le maxc).not_ge err
          have fresh : lam k ∉ U k := by
            intro hu
            have ho : corr (lam k) = 0 := by simpa only [corr,residual] using orth k hk'.le _ hu
            rw [ho,norm_zero] at maxc
            exact (lower.trans_le maxc).not_ge (mul_nonneg nonneg hpos.le)
          rw [us]
          exact ⟨Finset.insert_subset good hsub, by rw [Finset.card_insert_of_notMem fresh,hcard]⟩
      let t := suppCard s
      obtain ⟨inc,ct⟩ := progress t le_rfl
      have eqS := Finset.eq_of_subset_of_card_le inc (by rw [card,ct])
      have cs : suppCard (x t) ≤ t := by
        rw [← card]
        refine le_trans ?_ ct.le
        apply Finset.card_le_card
        intro i hi
        by_contra! hn
        have hh := xsupp t le_rfl i hn
        simpa [support,hh] using hi
      have feasible : Φ.mulVec (x t) = Φ.mulVec s := by
        cases ht : t with
        | zero =>
          have : support s = ∅ := Finset.card_eq_zero.mp (by rw [card]; exact ht)
          have hz : s = 0 := by
            funext i
            have hi : i ∉ support s := by simp [this]
            simpa [support] using hi
          rw [run.1,hz]
        | succ k =>
          have hk : k < suppCard s := by change k < t; omega
          have fit := ls k hk s (by intro i hi; rw [← ht,eqS] at hi; simpa [support] using hi)
          rw [sub_self] at fit
          have zn (v : Fin n → ℂ) : norm2 v = ‖WithLp.toLp 2 v‖ := by rw [EuclideanSpace.norm_eq]; rfl
          simp only [zn, WithLp.toLp_zero, norm_zero, norm_le_zero_iff] at fit
          have e := congrArg WithLp.ofLp fit
          exact (sub_eq_zero.mp (show Φ.mulVec s - Φ.mulVec (x (k+1)) = 0 from e)).symm
      by_contra hn
      exact (small _ feasible hn).not_ge cs

end CompressedSensingRadar
