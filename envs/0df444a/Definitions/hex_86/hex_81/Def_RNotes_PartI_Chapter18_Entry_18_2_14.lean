-- Prove2me | Definitions.hex_86.hex_81.Def_RNotes_PartI_Chapter18_Entry_18_2_14
-- name    : RNotes_PartI_Chapter18_Entry_18_2_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:06:16.417486+00:00
-- url     : https://prove2.me/theorems/8681fe0e-5110-586e-a590-76ff9b1f793b
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_14
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_14 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_30.hex_54.Def_RNotes_PartI_Chapter18_Entry_18_2_12
import Definitions.hex_b3.hex_e7.Def_RNotes_PartI_Chapter18_Entry_18_2_13
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.14

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.14.
The statement is the proposition `RNotes.PartI.Chapter18.entry14` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_14

open RNotes RNotes.PartI.Chapter18


open scoped BigOperators

private theorem diskPow (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-! The even and odd rows of the quadratic theta lattice. -/

private noncomputable def evenTerm (q : ℂ) (n : ℤ) : ℂ := q^(n^2)
private noncomputable def oddTerm (q : ℂ) (n : ℤ) : ℂ := q^(n*(n+1))

private theorem even_eq (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm q q n = evenTerm q n := by
  unfold ramanujanThetaTerm evenTerm
  rw [← pow_add, ← zpow_natCast, Nat.cast_add,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  congr 1
  nlinarith only [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]

private theorem odd_eq (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm (q^2) 1 n = oddTerm q n := by
  unfold ramanujanThetaTerm oddTerm
  rw [one_pow,mul_one,← pow_mul,← zpow_natCast,Nat.cast_mul,
    thetaForwardExponent_cast]
  change q^((2:ℤ)*thetaForwardInteger n) = q^(n*(n+1))
  rw [two_mul_thetaForwardInteger]

private theorem even_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (evenTerm q) := by
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact diskPow q hq 2 (by decide)
  have hs := thetaSummable_of_norm_mul_lt_one q q hd
  change Summable (ramanujanThetaTerm q q) at hs
  exact hs.congr (even_eq q)

private theorem odd_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (oddTerm q) := by
  have hd : ‖q^2 * (1:ℂ)‖ < 1 := by
    rw [mul_one]
    exact diskPow q hq 2 (by decide)
  have hs := thetaSummable_of_norm_mul_lt_one (q^2) 1 hd
  change Summable (ramanujanThetaTerm (q^2) 1) at hs
  exact hs.congr (odd_eq q)

private theorem odd_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, oddTerm q n) = 2 * psi (q^2) := by
  have hs := odd_summable q hq
  have hp : Summable (fun n : ℕ => oddTerm q (n:ℤ)) :=
    hs.comp_injective (by
      intro i j hij
      change (i:ℤ) = (j:ℤ) at hij
      omega)
  have hn : Summable (fun n : ℕ => oddTerm q (-((n:ℤ)+1))) :=
    hs.comp_injective (by
      intro i j hij
      change -((i:ℤ)+1) = -((j:ℤ)+1) at hij
      omega)
  have hneg (n : ℕ) : oddTerm q (-((n:ℤ)+1)) = oddTerm q (n:ℤ) := by
    unfold oddTerm
    congr 1
    ring
  have hnat (n : ℕ) : oddTerm q (n:ℤ) = (q^2)^(n*(n+1)/2) := by
    rw [← odd_eq, ramanujanThetaTerm, one_pow, mul_one,
      thetaForwardExponent_natCast]
  rw [tsum_of_nat_of_neg_add_one hp hn]
  simp_rw [hneg,hnat]
  unfold psi
  ring

private theorem pair_summable {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1*g p.2) := by
  have hm := hf.norm.mul_of_nonneg hg.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact hm.of_norm_bounded (fun p => by rw [norm_mul])

private theorem pair_tsum {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    (∑' p : ι × κ, f p.1*g p.2) =
      (∑' i, f i)*(∑' j, g j) := by
  calc
    _ = ∑' i : ι, ∑' j : κ, f i*g j := (pair_summable hf hg).tsum_prod
    _ = ∑' i : ι, f i*(∑' j, g j) := by
      apply tsum_congr
      intro i
      rw [tsum_mul_left]
    _ = _ := by rw [tsum_mul_right]

private def parityResidue (y : ℤ) : Fin 2 :=
  ⟨Int.toNat (y%2), by
    have h0 : 0 ≤ y%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : y%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

/-- (r,a,b) maps to (a-b,2b+r), using the parity of the second coordinate. -/
private def thetaParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1-p.2.2, 2*p.2.2+(p.1.val:ℤ))
  invFun p := (parityResidue p.2, p.1+p.2/2, p.2/2)
  left_inv p := by
    rcases p with ⟨r,a,b⟩
    have hr0 : 0 ≤ (r.val:ℤ) := by positivity
    have hr2 : (r.val:ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (2*b+(r.val:ℤ))%2 = (r.val:ℤ) := by omega
    have hd : (2*b+(r.val:ℤ))/2 = b := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((2*b+(r.val:ℤ))%2) = r.val
      rw [hm]
      simp
    · change (a-b+(2*b+(r.val:ℤ))/2, (2*b+(r.val:ℤ))/2) = (a,b)
      rw [hd]
      congr 1 <;> ring
  right_inv p := by
    rcases p with ⟨x,y⟩
    have h0 : 0 ≤ y%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change (x+y/2-y/2, 2*(y/2)+(Int.toNat (y%2):ℤ)) = (x,y)
    rw [hc]
    apply Prod.ext <;> omega

private noncomputable def quadTerm (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  q^(p.1^2+p.1*p.2+2*p.2^2)

private theorem row_even (q : ℂ) (hq0 : q ≠ 0) (a b : ℤ) :
    quadTerm q (thetaParity (0,a,b)) = evenTerm q a * evenTerm (q^7) b := by
  change q^((a-b)^2+(a-b)*(2*b+0)+2*(2*b+0)^2) =
    q^(a^2)*(q^(7:ℕ))^(b^2)
  have h7 : q^(7:ℕ) = q^(7:ℤ) := by rw [zpow_ofNat]
  rw [h7,← zpow_mul,← zpow_add₀ hq0]
  congr 1
  ring

private theorem row_odd (q : ℂ) (hq0 : q ≠ 0) (a b : ℤ) :
    quadTerm q (thetaParity (1,a,b)) =
      q^2 * (oddTerm q a * oddTerm (q^7) b) := by
  change q^((a-b)^2+(a-b)*(2*b+1)+2*(2*b+1)^2) =
    q^(2:ℕ)*(q^(a*(a+1))*(q^(7:ℕ))^(b*(b+1)))
  have h2 : q^(2:ℕ) = q^(2:ℤ) := by rw [zpow_ofNat]
  have h7 : q^(7:ℕ) = q^(7:ℤ) := by rw [zpow_ofNat]
  rw [h2,h7,← zpow_mul,← zpow_add₀ hq0,← zpow_add₀ hq0]
  congr 1
  ring

private theorem theta_dissection (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaT q = phi q * phi (q^7) + 4*(q^2*psi (q^2)*psi (q^14)) := by
  have h7 := diskPow q hq 7 (by decide)
  let f : ℤ × ℤ → ℂ := quadTerm q
  have he : Summable (fun p : ℤ × ℤ => f (thetaParity (0,p))) :=
    (pair_summable (even_summable q hq) (even_summable (q^7) h7)).congr
      (fun p => (row_even q hq0 p.1 p.2).symm)
  have ho : Summable (fun p : ℤ × ℤ => f (thetaParity (1,p))) :=
    ((pair_summable (odd_summable q hq) (odd_summable (q^7) h7)).mul_left
      (q^2)).congr (fun p => (row_odd q hq0 p.1 p.2).symm)
  have hs : Summable (fun p : Fin 2 × ℤ × ℤ => f (thetaParity p)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    constructor
    · intro i
      fin_cases i
      · exact he.norm
      · exact ho.norm
    · exact Summable.of_finite
  have h0 : (∑' p : ℤ × ℤ, f (thetaParity (0,p))) = phi q * phi (q^7) := by
    calc
      _ = ∑' p : ℤ × ℤ, evenTerm q p.1 * evenTerm (q^7) p.2 :=
        tsum_congr (fun p => row_even q hq0 p.1 p.2)
      _ = _ := pair_tsum (even_summable q hq) (even_summable (q^7) h7)
  have h1 : (∑' p : ℤ × ℤ, f (thetaParity (1,p))) =
      4*(q^2*psi (q^2)*psi (q^14)) := by
    calc
      _ = ∑' p : ℤ × ℤ, q^2*(oddTerm q p.1 * oddTerm (q^7) p.2) :=
        tsum_congr (fun p => row_odd q hq0 p.1 p.2)
      _ = q^2*((∑' a : ℤ, oddTerm q a)*(∑' b : ℤ, oddTerm (q^7) b)) := by
        rw [tsum_mul_left,pair_tsum (odd_summable q hq) (odd_summable (q^7) h7)]
      _ = _ := by
        rw [odd_tsum q hq,odd_tsum (q^7) h7,show (q^7)^2=q^14 by ring]
        ring
  calc
    thetaT q = ∑' p : ℤ × ℤ, f p := rfl
    _ = ∑' p : Fin 2 × ℤ × ℤ, f (thetaParity p) := (thetaParity.tsum_eq f).symm
    _ = ∑' i : Fin 2, ∑' p : ℤ × ℤ, f (thetaParity (i,p)) := hs.tsum_prod
    _ = _ := by rw [tsum_fintype,Fin.sum_univ_two,h0,h1]

/-! Reconcile the Lambert series in Entries 18.2.12 and 18.2.13. -/

private noncomputable def lambert (q : ℂ) (n : ℕ) : ℂ :=
  (chi7 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))

private noncomputable def signedLambert (q : ℂ) (n : ℕ) : ℂ :=
  (chi7 (n+1):ℂ)*q^(n+1)/(1-(-q)^(n+1))

private noncomputable def correction (q : ℂ) (n : ℕ) : ℂ :=
  if n%2=0 then lambert (q^2) n else 0

private theorem chi_norm (n : ℕ) : ‖(chi7 n : ℂ)‖ ≤ 1 := by
  unfold chi7
  split_ifs <;> norm_num

private theorem lambert_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (lambert q) := by
  have hf : Summable (fun n : ℕ => q^n/(1-q^n)) := by
    simpa using
      (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
  have hs : Summable (fun n : ℕ => q^(n+1)/(1-q^(n+1))) :=
    hf.comp_injective (by
      intro i j hij
      change i+1=j+1 at hij
      omega)
  apply hs.norm.of_norm_bounded
  intro n
  rw [lambert,mul_div_assoc,norm_mul]
  calc
    _ ≤ 1*‖q^(n+1)/(1-q^(n+1))‖ :=
      mul_le_mul_of_nonneg_right (chi_norm (n+1)) (norm_nonneg _)
    _ = _ := one_mul _

private theorem correction_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (correction q) := by
  have hs := lambert_summable (q^2) (diskPow q hq 2 (by decide))
  apply hs.norm.of_norm_bounded
  intro n
  unfold correction
  split_ifs <;> simp

private theorem one_sub_pow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    1-q^n ≠ 0 := by
  intro he
  have h : q^n = 1 := by linear_combination -he
  have hlt := diskPow q hq n hn
  rw [h,norm_one] at hlt
  exact (lt_irrefl _ hlt)

private theorem scalar_identity (z : ℂ) (h1 : 1-z ≠ 0) (h2 : 1-z^2 ≠ 0) :
    z/(1-z)-2*(z^2/(1-z^2)) = z/(1+z) := by
  have hp : 1+z ≠ 0 := by
    intro h
    apply h2
    linear_combination (1-z)*h
  field_simp [h1,h2,hp] <;> ring

private theorem lambert_term (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    lambert q n - 2*correction q n = signedLambert q n := by
  by_cases he : n%2=0
  · have hodd : Odd (n+1) := ⟨n/2, by omega⟩
    have hsign : (-q)^(n+1) = -(q^(n+1)) := hodd.neg_pow q
    have hpow : (q^2)^(n+1) = (q^(n+1))^2 := by
      rw [← pow_mul,Nat.mul_comm 2 (n+1),pow_mul]
    have h1 := one_sub_pow q hq (n+1) (by omega)
    have h2 : 1-(q^(n+1))^2 ≠ 0 := by
      rw [← pow_mul]
      exact one_sub_pow q hq ((n+1)*2) (by omega)
    have h := scalar_identity (q^(n+1)) h1 h2
    simp only [correction,if_pos he,lambert,signedLambert,hsign,sub_neg_eq_add,hpow,
      mul_div_assoc]
    linear_combination (chi7 (n+1):ℂ)*h
  · have heven : Even (n+1) := ⟨(n+1)/2, by omega⟩
    have hsign : (-q)^(n+1) = q^(n+1) := heven.neg_pow q
    simp [correction,he,lambert,signedLambert,hsign]

private theorem correction_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, correction q n) =
      ∑' n : ℕ, (chi7 (2*n+1):ℂ)*(q^2)^(2*n+1)/(1-(q^2)^(2*n+1)) := by
  have hs := correction_summable q hq
  have he : Summable (fun n : ℕ => correction q (2*n)) :=
    hs.comp_injective (by
      intro i j hij
      change 2*i=2*j at hij
      omega)
  have ho : Summable (fun n : ℕ => correction q (2*n+1)) :=
    hs.comp_injective (by
      intro i j hij
      change 2*i+1=2*j+1 at hij
      omega)
  have heq : (∑' n : ℕ, correction q (2*n)) =
      ∑' n : ℕ, (chi7 (2*n+1):ℂ)*(q^2)^(2*n+1)/(1-(q^2)^(2*n+1)) := by
    apply tsum_congr
    intro n
    simp only [correction,if_pos (show (2*n)%2=0 by omega),lambert]
  have hoq : (∑' n : ℕ, correction q (2*n+1)) = 0 := by
    calc
      _ = ∑' _ : ℕ, (0:ℂ) := by
        apply tsum_congr
        intro n
        simp only [correction,if_neg (show (2*n+1)%2 ≠ 0 by omega)]
      _ = _ := tsum_zero
  have h := tsum_even_add_odd he ho
  rw [heq,hoq,add_zero] at h
  exact h.symm

private theorem lambert_identity (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, signedLambert q n) =
      (∑' n : ℕ, lambert q n) - 2*(∑' n : ℕ, correction q n) := by
  calc
    _ = ∑' n : ℕ, (lambert q n - 2*correction q n) :=
      tsum_congr (fun n => (lambert_term q hq n).symm)
    _ = _ := by
      rw [(lambert_summable q hq).tsum_sub ((correction_summable q hq).mul_left 2),
        tsum_mul_left]

private theorem theta_zero : thetaT 0 = 1 := by
  unfold thetaT
  rw [tsum_eq_single ((0:ℤ),(0:ℤ))]
  · norm_num
  · intro p hp
    have hn : p.1^2+p.1*p.2+2*p.2^2 ≠ 0 := by
      intro hz
      have hy : p.2 = 0 := by
        by_contra hne
        have hpos : 0 < p.2^2 := sq_pos_of_ne_zero hne
        nlinarith only [hz,hpos,sq_nonneg (2*p.1+p.2)]
      have hx : p.1 = 0 := by
        by_contra hne
        have hpos : 0 < p.1^2 := sq_pos_of_ne_zero hne
        rw [hy] at hz
        nlinarith only [hz,hpos]
      exact hp (Prod.ext hx hy)
    simp [zero_zpow,hn]

/-- Entry 18.2.14: `entry14` holds for all parameters. -/
theorem entry_18_2_14 (q : ℂ) : RNotes.PartI.Chapter18.entry14 q := by
  unfold entry14
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    rw [theta_zero]
    have hs : (∑' n : ℕ, (chi7 (n+1):ℂ)*(0:ℂ)^(n+1)/(1-(0:ℂ)^(n+1))) = 0 := by
      calc
        _ = ∑' _ : ℕ, (0:ℂ) := by
          apply tsum_congr
          intro n
          simp [zero_pow (show n+1 ≠ 0 by omega)]
        _ = _ := tsum_zero
    rw [hs]
    ring
  · have h12 := RNotes.PartI.Chapter18.Entry_18_2_12.entry_18_2_12 q hq
    change phi q * phi (q^7) = 1+2*(∑' n : ℕ, signedLambert q n) at h12
    have h13 := RNotes.PartI.Chapter18.Entry_18_2_13.entry_18_2_13 (q^2)
      (diskPow q hq 2 (by decide))
    change q^2*psi (q^2)*psi ((q^2)^7) =
      ∑' n : ℕ, (chi7 (2*n+1):ℂ)*(q^2)^(2*n+1)/(1-(q^2)^(2*n+1)) at h13
    rw [show (q^2)^7=q^14 by ring] at h13
    have ht := theta_dissection q hq hq0
    rw [h12,h13,← correction_tsum q hq,lambert_identity q hq] at ht
    change thetaT q = 1+2*(∑' n : ℕ, lambert q n)
    linear_combination ht

end RNotes.PartI.Chapter18.Entry_18_2_14


