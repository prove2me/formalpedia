-- Prove2me | solution 1 for ssc_d1_grid_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:25.209598+00:00
-- url     : https://prove2.me/submissions/28563259-1f63-4db3-80cc-fe2fc4932202

import Definitions.hex_b5.hex_70.Def_SscGrid
import Theorems.hex_5a.hex_5e.Thm_ssc_d1_difference_grid
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
private theorem splitResidue (a x : ℕ) (hx : x ≠ 0) (bound : x < 2^(a+1)) :
    ∃ v d : ℕ, Odd v ∧ x = x.gcd (2^(a+1)) * v ∧
      2^(a+1) = x.gcd (2^(a+1)) * (2*d) := by
  obtain ⟨j,v,hv,hxv⟩ := Nat.exists_eq_two_pow_mul_odd hx
  have vp : 0 < v := by obtain ⟨k,h⟩ := hv; omega
  have hj : j < a+1 := by
    have lt : 2^j < 2^(a+1) := (Nat.le_mul_of_pos_right (2^j) vp).trans_lt (hxv ▸ bound)
    by_contra! hg
    exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
  have eqPow : 2^(a+1) = 2^j * 2^(a+1-j) := by rw [← pow_add]; congr 1; omega
  have gcd : x.gcd (2^(a+1)) = 2^j := by
    calc
      _ = (2^j * v).gcd (2^j * 2^(a+1-j)) := congrArg₂ Nat.gcd hxv eqPow
      _ = _ := by rw [Nat.gcd_mul_left, (hv.coprime_two_right.pow_right _).gcd_eq_one, mul_one]
  refine ⟨v,2^(a-j),hv,by rwa [gcd],?_⟩
  rw [gcd, eqPow, show a+1-j = (a-j)+1 by omega, pow_succ]
  ac_rfl

private theorem oddPart {a : ℕ} (t q : Ssc.D1.Grid a) (neq : q ≠ t) :
    ∃ v : ℤ, Odd v ∧ (t.val:ℤ)-q.val = Ssc.D1.dyadicContent (t-q)*v := by
  let z := t-q
  have zn : z.val ≠ 0 := (ZMod.val_eq_zero _).not.mpr (sub_ne_zero.mpr neq.symm)
  obtain ⟨v,d,⟨h,hv⟩,valEq,sizeEq⟩ := splitResidue a z.val zn z.val_lt
  let g := Ssc.D1.dyadicContent z
  have hval : (z.val:ℤ) = g * (v:ℤ) := by dsimp [g,Ssc.D1.dyadicContent]; exact_mod_cast valEq
  have hsize : ((2^(a+1):ℕ):ℤ) = g * (2*(d:ℤ)) := by
    dsimp [g,Ssc.D1.dyadicContent]; exact_mod_cast sizeEq
  have cong : (t.val:ℤ)-(q.val:ℤ) ≡ (z.val:ℤ) [ZMOD ((2^(a+1):ℕ):ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp [z]
  obtain ⟨k,eq⟩ := Int.modEq_iff_add_fac.mp cong
  refine ⟨(v:ℤ)-2*d*k, ⟨(h:ℤ)-d*k, ?_⟩, ?_⟩
  · rw [hv]
    push_cast
    ring
  · change _ = g * _
    rw [hval, hsize] at eq
    linear_combination -eq

theorem solution (a : ℕ) (t : Ssc.D1.Grid a) :
    ∃ u : ℤ, Odd u ∧ Ssc.D1.derivativeAt t = Ssc.D1.commonContent a * u := by
  classical
  let S := Finset.univ.erase t
  have pieces (q : Ssc.D1.Grid a) : ∃ v : ℤ, Odd v ∧
      (q ∈ S → (t.val:ℤ)-q.val = Ssc.D1.dyadicContent (t-q)*v) := by
    by_cases eq : q=t
    · exact ⟨1,odd_one,fun h => ((Finset.mem_erase.mp h).1 eq).elim⟩
    · obtain ⟨v,hv,h⟩ := oddPart t q eq
      exact ⟨v,hv,fun _ => h⟩
  choose v odd equal using pieces
  refine ⟨S.prod v, ?_, ?_⟩
  · exact Finset.prod_induction v Odd (fun _ _ => Odd.mul) odd_one (fun q _ => odd q)
  · calc
      Ssc.D1.derivativeAt t = S.prod (fun q => Ssc.D1.dyadicContent (t-q) * v q) :=
        Finset.prod_congr rfl (fun q h => equal q h)
      _ = _ := by rw [Finset.prod_mul_distrib, show S.prod (fun q => Ssc.D1.dyadicContent (t-q)) =
        Ssc.D1.commonContent a from ssc_d1_difference_grid a t _]
