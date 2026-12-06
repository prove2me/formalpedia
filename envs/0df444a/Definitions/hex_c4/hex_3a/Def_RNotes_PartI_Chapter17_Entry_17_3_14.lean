-- Prove2me | Definitions.hex_c4.hex_3a.Def_RNotes_PartI_Chapter17_Entry_17_3_14
-- name    : RNotes_PartI_Chapter17_Entry_17_3_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:55.357364+00:00
-- url     : https://prove2.me/theorems/c43abb72-3754-5968-bac3-5c26e35fab51
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_14
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 72 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_14 of the rnote repository at 70aab5fc.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.14

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.14.
The statement is the proposition `RNotes.PartI.Chapter17.e17314` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_14

open RNotes RNotes.PartI.Chapter17

open Filter Topology
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter05.ThetaConstants
open scoped BigOperators

/- Signed pentagonal dissection, adapted from the pinned Chapter 5
   ClassInvariant23Proof implementation. The norm is x²+7y² here.
   The two inverse maps have norm multiplier 4; the even images cancel. -/

private abbrev Pair := ℤ × ℤ
private def N (p : Pair) : ℤ := p.1^2 + 7*p.2^2
private def L (p : Pair) : Prop := p.1%6=1 ∧ p.2%6=1
private def sg (s : Bool) : ℤ := if s then 1 else -1
private def ap (s : Bool) (p : Pair) : Prop := L p ∧ (p.1-sg s*p.2)%8=0
private def bp (s : Bool) (p : Pair) : Prop := L p ∧ (p.1-3*sg s*p.2)%8=0
private def hp (s : Bool) (p : Pair) : Prop := L p ∧ (p.1-sg s*p.2)%4=0
private def mid (s : Bool) (p : Pair) : Prop :=
  p.1%3=1 ∧ p.2%3=1 ∧ (p.1+sg s*p.2)%4=2
private def midEven (p : Pair) : Prop :=
  p.1%3=1 ∧ p.2%3=1 ∧ p.1%2=0 ∧ p.2%2=0 ∧ (p.1+p.2)%4=2

private lemma N_nonneg (p : Pair) : 0 ≤ N p := by unfold N; positivity

private lemma natAbs_le_sq (x : ℤ) : (x.natAbs : ℤ) ≤ x^2 := by
  cases x with
  | ofNat n =>
    change (n:ℤ) ≤ (n:ℤ)^2
    exact_mod_cast (show n ≤ n^2 by rw [pow_two]; exact Nat.le_mul_self n)
  | negSucc n =>
    change ((n+1:ℕ):ℤ) ≤ (-((n+1:ℕ):ℤ))^2
    push_cast
    nlinarith [sq_nonneg (n:ℤ), show (0:ℤ) ≤ (n:ℤ) by positivity]

private lemma natAbs_lower (x : ℤ) : -(x.natAbs:ℤ) ≤ x := by
  cases x <;> simp <;> omega

private lemma pow_anti (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {i j : ℕ} (h : i ≤ j) : t^j ≤ t^i := by
  calc
    t^j = t^i*t^(j-i) := by rw [← pow_add]; congr 1; omega
    _ ≤ t^i := mul_le_of_le_one_right (pow_nonneg ht _) (pow_le_one₀ ht ht1)

private noncomputable def w (t : ℝ) (p : Pair) : ℝ := t^(N p).toNat

private lemma w_zpow (t : ℝ) (p : Pair) : w t p = t^N p := by
  rw [w, ← zpow_natCast, Int.toNat_of_nonneg (N_nonneg p)]

private lemma geom_int (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℤ => t^j.natAbs) := by
  have h := summable_geometric_of_lt_one ht ht1
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using h

private lemma w_sum (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    Summable (w t) := by
  have h := geom_int t ht ht1
  have hn : Summable (fun j : ℤ => ‖t^j.natAbs‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)] using h
  have hprod := summable_mul_of_summable_norm hn hn
  apply hprod.of_nonneg_of_le
  · intro p; exact pow_nonneg ht _
  · intro p
    change t^(N p).toNat ≤ t^p.1.natAbs*t^p.2.natAbs
    rw [← pow_add]
    apply pow_anti t ht ht1.le
    have h₁ := natAbs_le_sq p.1
    have h₂ := natAbs_le_sq p.2
    have h₃ : (p.1.natAbs:ℤ)+(p.2.natAbs:ℤ) ≤ N p := by
      unfold N; nlinarith [sq_nonneg p.2]
    have h₄ := Int.toNat_of_nonneg (N_nonneg p)
    omega

private noncomputable def raw (P : Pair → Prop) (t : ℝ) : ℝ :=
  ∑' p : {p // P p}, w t p.val

private noncomputable def cut (P : Pair → Prop) (t : ℝ) (p : Pair) : ℝ := by
  classical
  exact if P p then w t p else 0

private lemma raw_cut (P : Pair → Prop) (t : ℝ) :
    raw P t = ∑' p : Pair, cut P t p := by
  classical
  change (∑' p : {p | P p}, w t p.val) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro p
  by_cases h : P p <;> simp [cut, Set.indicator, h]

private lemma cut_sum (P : Pair → Prop) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    Summable (cut P t) := by
  classical
  apply (w_sum t ht ht1).of_norm_bounded
  intro p
  by_cases h : P p <;> simp [cut, h, w, Real.norm_eq_abs, abs_of_nonneg ht, pow_nonneg ht]

private lemma raw_split (P Q R : Pair → Prop) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (h : ∀ p, P p ↔ Q p ∨ R p) (hd : ∀ p, ¬ (Q p ∧ R p)) :
    raw P t = raw Q t + raw R t := by
  classical
  rw [raw_cut, raw_cut, raw_cut, ← (cut_sum Q t ht ht1).tsum_add (cut_sum R t ht ht1)]
  apply tsum_congr
  intro p
  by_cases hq : Q p
  · have hr : ¬ R p := fun hr => hd p ⟨hq,hr⟩
    simp [cut,h p,hq,hr]
  · by_cases hr : R p <;> simp [cut,h p,hq,hr]

private lemma raw_map (P Q : Pair → Prop) (t : ℝ) (m : ℕ) (f g : Pair → Pair)
    (hf : ∀ p, Q p → P (f p)) (hg : ∀ p, P p → Q (g p))
    (hl : ∀ p, Q p → g (f p)=p) (hr : ∀ p, P p → f (g p)=p)
    (hN : ∀ p, Q p → N (f p)=(m:ℤ)*N p) :
    raw P t = raw Q (t^m) := by
  let e : {p // Q p} ≃ {p // P p} :=
    { toFun := fun p => ⟨f p.val,hf p.val p.property⟩
      invFun := fun p => ⟨g p.val,hg p.val p.property⟩
      left_inv := fun p => Subtype.ext (hl p.val p.property)
      right_inv := fun p => Subtype.ext (hr p.val p.property) }
  unfold raw
  calc
    (∑' p : {p // P p}, w t p.val) =
        (∑' p : {p // Q p}, w t (f p.val)) := (e.tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro p
      have he : ((N (f p.val)).toNat:ℤ) = (m:ℤ)*((N p.val).toNat:ℤ) := by
        rw [Int.toNat_of_nonneg (N_nonneg _), Int.toNat_of_nonneg (N_nonneg _)]
        exact hN p.val p.property
      have he' : (N (f p.val)).toNat = m*(N p.val).toNat := by exact_mod_cast he
      rw [w, w, he', pow_mul]

private def down (s : Bool) (p : Pair) : Pair :=
  if s then (-(3*p.1+7*p.2)/8, -(p.1-3*p.2)/8)
  else ((3*p.1-7*p.2)/8, -(p.1+3*p.2)/8)

private def up (s : Bool) (p : Pair) : Pair :=
  if s then (-(3*p.1+7*p.2)/2, -(p.1-3*p.2)/2)
  else ((3*p.1-7*p.2)/2, -(p.1+3*p.2)/2)

private lemma up_mem (s : Bool) (p : Pair) (h : mid s p) : bp s (up s p) := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid,bp,L,up,sg] at * <;> omega

private lemma down_mem (s : Bool) (p : Pair) (h : bp s p) : mid s (down s p) := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid,bp,L,down,sg] at * <;> omega

private lemma down_up (s : Bool) (p : Pair) (h : mid s p) : down s (up s p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid,down,up,sg] at * <;> omega

private lemma up_down (s : Bool) (p : Pair) (h : bp s p) : up s (down s p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [bp,L,down,up,sg] at * <;> omega

private lemma N_up (s : Bool) (p : Pair) (h : mid s p) : N (up s p)=4*N p := by
  cases s
  · have hx : 2*(up false p).1=3*p.1-7*p.2 := by
      rcases p with ⟨x,y⟩
      simp [mid,up,sg] at * <;> omega
    have hy : 2*(up false p).2= -(p.1+3*p.2) := by
      rcases p with ⟨x,y⟩
      simp [mid,up,sg] at * <;> omega
    have hx2 := congrArg (fun z : ℤ => z^2) hx
    have hy2 := congrArg (fun z : ℤ => z^2) hy
    simp only [N]
    nlinarith only [hx2,hy2]
  · have hx : 2*(up true p).1= -(3*p.1+7*p.2) := by
      rcases p with ⟨x,y⟩
      simp [mid,up,sg] at * <;> omega
    have hy : 2*(up true p).2= -(p.1-3*p.2) := by
      rcases p with ⟨x,y⟩
      simp [mid,up,sg] at * <;> omega
    have hx2 := congrArg (fun z : ℤ => z^2) hx
    have hy2 := congrArg (fun z : ℤ => z^2) hy
    simp only [N]
    nlinarith only [hx2,hy2]

private lemma raw_bp_mid (s : Bool) (t : ℝ) :
    raw (bp s) t = raw (mid s) (t^4) :=
  raw_map (bp s) (mid s) t 4 (up s) (down s) (up_mem s) (down_mem s)
    (down_up s) (up_down s) (by intro p h; simpa using N_up s p h)

private lemma mid_split (s : Bool) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    raw (mid s) t = raw (hp s) t + raw midEven t := by
  apply raw_split _ _ _ t ht ht1
  · rintro ⟨x,y⟩
    cases s <;> simp [mid,hp,L,midEven,sg] <;> omega
  · rintro ⟨x,y⟩
    cases s <;> simp [hp,L,midEven,sg] <;> omega

private lemma hp_split (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    raw (hp true) t = raw (ap true) t + raw (bp false) t ∧
    raw (hp false) t = raw (ap false) t + raw (bp true) t := by
  constructor
  · apply raw_split _ _ _ t ht ht1
    · rintro ⟨x,y⟩; simp [hp,ap,bp,L,sg]; omega
    · rintro ⟨x,y⟩; simp [ap,bp,L,sg]; omega
  · apply raw_split _ _ _ t ht ht1
    · rintro ⟨x,y⟩; simp [hp,ap,bp,L,sg]; omega
    · rintro ⟨x,y⟩; simp [ap,bp,L,sg]; omega

private noncomputable def signedL (t : ℝ) : ℝ :=
  raw (ap true) t - raw (ap false) t + (raw (bp false) t - raw (bp true) t)

private noncomputable def signedNeg (t : ℝ) : ℝ :=
  raw (ap true) t - raw (ap false) t + (raw (bp true) t - raw (bp false) t)

private noncomputable def bdiff (t : ℝ) : ℝ := raw (bp false) t - raw (bp true) t
private lemma bdiff_eq (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    bdiff t = -signedL (t^4) := by
  have h0 : 0 ≤ t^4 := by positivity
  have h1 : t^4 < 1 := pow_lt_one₀ ht.le ht1 (by decide)
  have h := hp_split (t^4) h0 h1
  unfold bdiff signedL
  rw [raw_bp_mid false t, raw_bp_mid true t,
    mid_split false (t^4) h0 h1, mid_split true (t^4) h0 h1,
    h.1,h.2]
  ring

private def pent (j : ℤ) : ℤ := j*(3*j+1)/2

private lemma pent_twice (j : ℤ) : 2*pent j=j*(3*j+1) := by
  let a := j/2
  have h : j=2*a ∨ j=2*a+1 := by dsimp [a]; omega
  rcases h with h|h
  · have h' : j*(3*j+1)=2*(a*(6*a+1)) := by rw [h]; ring
    unfold pent; omega
  · have h' : j*(3*j+1)=2*((2*a+1)*(3*a+2)) := by rw [h]; ring
    unfold pent; omega

private lemma pent_ge_abs (j : ℤ) : (j.natAbs:ℤ) ≤ pent j := by
  nlinarith only [pent_twice j,natAbs_le_sq j,natAbs_lower j]

private lemma pent_nonneg (j : ℤ) : 0 ≤ pent j :=
  (Int.natCast_nonneg _).trans (pent_ge_abs j)

private lemma pent_mod2 (j : ℤ) : pent j%2=(j%4)/2 := by
  let a := j/4
  let b := j%4
  have h : j=4*a+b := by dsimp [a,b]; omega
  have h₁ := pent_twice j
  have h₂ := pent_twice b
  have he : pent j=2*(12*a^2+6*a*b+a)+pent b := by
    have h₃ : j*(3*j+1)=(4*a+b)*(3*(4*a+b)+1) := by rw [← h]
    nlinarith only [h₁,h₂,h₃]
  have hm : pent j%2=pent b%2 := by omega
  have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by dsimp [b]; omega
  change pent j%2=b/2
  rw [hm]
  rcases hb with h|h|h|h <;> rw [h] <;> norm_num [pent]

private lemma zpow_sign (j : ℤ) : (-1:ℝ)^j=if j%2=0 then 1 else -1 := by
  calc
    (-1:ℝ)^j = (-1:ℝ)^(2*(j/2)+j%2) := by congr 1; omega
    _ = _ := by
      rw [zpow_add₀ (by norm_num : (-1:ℝ)≠0),zpow_mul]
      norm_num
      have h : j%2=0 ∨ j%2=1 := by omega
      rcases h with h|h <;> simp [h]

private noncomputable def term (q : ℝ) (j : ℤ) : ℝ := (-1:ℝ)^j*q^pent j
private noncomputable abbrev E (q : ℝ) : ℝ := qPochR q q

private lemma term_norm_sum (q : ℝ) (hq : |q|<1) : Summable (fun j : ℤ => ‖term q j‖) := by
  apply (geom_int |q| (abs_nonneg _) hq).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  calc
    ‖term q j‖ = |q|^pent j := by simp [term,norm_mul,norm_zpow,Real.norm_eq_abs]
    _ = |q|^(pent j).toNat := by rw [← zpow_natCast,Int.toNat_of_nonneg (pent_nonneg j)]
    _ ≤ |q|^j.natAbs := by
      apply pow_anti |q| (abs_nonneg _) hq.le
      have h := pent_ge_abs j
      have h' := Int.toNat_of_nonneg (pent_nonneg j)
      omega

private lemma E_series (q : ℝ) (hq : |q|<1) (hq0 : q≠0) : E q=∑' j : ℤ, term q j := by
  have hC : ‖(q:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hq
  have h0C : (q:ℂ)≠0 := by exact_mod_cast hq0
  have h := RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct_eq_tsum (q:ℂ) hC h0C
  have he : (E q:ℂ)=RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct (q:ℂ) := by
    rw [Euler251Products.poch_cast q q hq]
    unfold RNotes.qPochhammerInfinity RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct
    apply tprod_congr
    intro n
    simp [RNotes.qPochhammerFactor,RNotesQseries.PartI.Ch04.eulerPentagonalProductFactor,pow_succ,mul_comm]
  have hs := (term_norm_sum q hq).of_norm
  have hc := (hs.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
  change (∑' j : ℤ, (term q j : ℂ)) = Complex.ofReal (∑' j : ℤ, term q j) at hc
  apply Complex.ofReal_injective
  rw [he,h,← hc]
  apply tsum_congr
  intro j
  simp only [term,pent,Complex.ofReal_mul,Complex.ofReal_zpow,
    Complex.ofReal_neg,Complex.ofReal_one]

private def lat : Pair ≃ {p : Pair // L p} :=
  { toFun := fun p => ⟨(6*p.1+1,6*p.2+1),by simp [L] <;> omega⟩
    invFun := fun p => (p.val.1/6,p.val.2/6)
    left_inv := by rintro ⟨x,y⟩; simp <;> omega
    right_inv := by
      rintro ⟨⟨x,y⟩,h⟩
      apply Subtype.ext
      simp [L] at h
      change (6*(x/6)+1,6*(y/6)+1)=(x,y)
      simp <;> omega }

private noncomputable def weighted (flip : Bool) (t : ℝ) (p : Pair) : ℝ :=
  cut (ap true) t p-cut (ap false) t p +
    (if flip then cut (bp true) t p-cut (bp false) t p
      else cut (bp false) t p-cut (bp true) t p)

private lemma weighted_sum (flip : Bool) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    (∑' p : Pair, weighted flip t p)=if flip then signedNeg t else signedL t := by
  have hA (s : Bool) := cut_sum (ap s) t ht ht1
  have hB (s : Bool) := cut_sum (bp s) t ht ht1
  cases flip
  · simp only [weighted,Bool.false_eq_true,if_false,signedL,raw_cut]
    rw [((hA true).sub (hA false)).tsum_add ((hB false).sub (hB true)),
      (hA true).tsum_sub (hA false),(hB false).tsum_sub (hB true)]
  · simp only [weighted,if_true,signedNeg,raw_cut]
    rw [((hA true).sub (hA false)).tsum_add ((hB true).sub (hB false)),
      (hA true).tsum_sub (hA false),(hB true).tsum_sub (hB false)]

private lemma weighted_subtype (flip : Bool) (t : ℝ) :
    (∑' p : {p : Pair // L p}, weighted flip t p.val) =
      ∑' p : Pair, weighted flip t p := by
  classical
  change (∑' p : {p | L p}, weighted flip t p.val) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro p
  by_cases h : L p <;> simp [Set.indicator,h,weighted,cut,ap,bp]

private lemma weighted_sign (flip : Bool) (t : ℝ) (m n : ℤ) :
    weighted flip t (6*m+1,6*n+1) =
      (-1:ℝ)^((m+(if flip then pent m else 0))+(n+(if flip then 7*pent n else 0)))*
        w t (6*m+1,6*n+1) := by
  classical
  have hm := pent_mod2 m
  have hn := pent_mod2 n
  have hL : L (6*m+1,6*n+1) := by simp [L] <;> omega
  have hm4 : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
  have hn4 : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  cases flip <;> simp [weighted,cut,ap,bp,hL,sg,zpow_sign] <;>
    split_ifs <;> (first | omega | (try ring))
  all_goals
    exfalso
    simp only [Int.dvd_iff_emod_eq_zero] at *
    first
    | omega
    | rcases hm4 with hm0 | hm1 | hm2 | hm3 <;>
        rcases hn4 with hn0 | hn1 | hn2 | hn3 <;> omega

private def base (flip : Bool) (t : ℝ) : ℝ := if flip then -(t^24) else t^24

private lemma term_at (flip : Bool) (t : ℝ) (d : ℕ) (j : ℤ) :
    term ((base flip t)^d) j =
      (-1:ℝ)^(j+(if flip then (d:ℤ)*pent j else 0)) * t^(24*(d:ℤ)*pent j) := by
  cases flip
  · change (-1:ℝ)^j*((t^24)^d)^pent j=(-1:ℝ)^(j+0)*t^(24*(d:ℤ)*pent j)
    rw [add_zero,← zpow_natCast (t^24) d,← zpow_mul,← zpow_natCast t 24,← zpow_mul]
    congr 2 <;> ring
  · change (-1:ℝ)^j*((-(t^24))^d)^pent j=
      (-1:ℝ)^(j+(d:ℤ)*pent j)*t^(24*(d:ℤ)*pent j)
    rw [← zpow_natCast (-(t^24)) d,← zpow_mul,show -(t^24)=(-1:ℝ)*(t^24) by ring,
      mul_zpow,← zpow_natCast t 24,← zpow_mul,← mul_assoc,← zpow_add₀ (by norm_num : (-1:ℝ)≠0)]
    congr 2 <;> ring

private lemma weight_term (flip : Bool) (t : ℝ) (ht : 0 < t) (m n : ℤ) :
    weighted flip t (6*m+1,6*n+1) =
      t^8*(term (base flip t) m*term ((base flip t)^7) n) := by
  have hN : N (6*m+1,6*n+1)=8+24*pent m+24*7*pent n := by
    simp [N]
    nlinarith only [pent_twice m,pent_twice n]
  have h₁ := term_at flip t 1 m
  have h₁' : term (base flip t) m =
      (-1:ℝ)^(m+(if flip then pent m else 0))*t^(24*pent m) := by simpa using h₁
  have h8 : t ^ (8 : ℤ) = t ^ (8 : ℕ) := by
    simpa only [show ((8 : ℕ) : ℤ) = (8 : ℤ) by decide] using
      (zpow_natCast t 8)
  have h7 : ((7 : ℕ) : ℤ) = (7 : ℤ) := by decide
  rw [weighted_sign,w_zpow,h₁',term_at flip t 7 n]
  rw [hN,zpow_add₀ ht.ne',zpow_add₀ ht.ne',zpow_add₀ (by norm_num : (-1:ℝ)≠0)]
  simp only [h8,h7] <;> ring

private lemma signed_products (flip : Bool) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (if flip then signedNeg t else signedL t) =
      t^8*(E (base flip t)*E ((base flip t)^7)) := by
  have hbase : |base flip t|<1 := by
    cases flip <;> simp [base,abs_of_pos (pow_pos ht _),pow_lt_one₀ ht.le ht1 (by decide : (24:ℕ)≠0)]
  have hbase0 : base flip t≠0 := by
    cases flip <;> simp [base,(pow_ne_zero 24 ht.ne')]
  have h7 : |(base flip t)^7|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hbase (by decide)
  have hprod : E (base flip t)*E ((base flip t)^7) =
      ∑' p : Pair, term (base flip t) p.1*term ((base flip t)^7) p.2 := by
    rw [E_series _ hbase hbase0,E_series _ h7 (pow_ne_zero _ hbase0)]
    exact tsum_mul_tsum_of_summable_norm (term_norm_sum _ hbase) (term_norm_sum _ h7)
  calc
    _ = ∑' p : Pair, weighted flip t p := (weighted_sum flip t ht.le ht1).symm
    _ = ∑' p : {p : Pair // L p}, weighted flip t p.val := (weighted_subtype flip t).symm
    _ = ∑' p : Pair, weighted flip t (6*p.1+1,6*p.2+1) := (lat.tsum_eq _).symm
    _ = ∑' p : Pair, t^8*(term (base flip t) p.1*term ((base flip t)^7) p.2) :=
      tsum_congr (fun p => weight_term flip t ht p.1 p.2)
    _ = _ := by rw [tsum_mul_left,← hprod]

private lemma euler7_t (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    let q := t^24
    E (-q)*E (-(q^7))-E q*E (q^7) =
      2*q*E (q^4)*E (q^28) := by
  dsimp only
  have h₁ := signed_products false t ht ht1
  have h₂ := signed_products true t ht ht1
  have h₃ := signed_products false (t^4) (by positivity)
    (pow_lt_one₀ ht.le ht1 (by decide))
  simp only [base,Bool.false_eq_true,if_false,if_true] at h₁ h₂ h₃
  have hodd : (-(t^24))^7= -((t^24)^7) := by ring
  rw [hodd] at h₂
  have hD := bdiff_eq t ht ht1
  have h : signedNeg t-signedL t=2*signedL (t^4) := by
    unfold bdiff at hD
    unfold signedNeg signedL at *
    linarith
  rw [h₁,h₂,h₃] at h
  simp only [← pow_mul] at h ⊢
  norm_num at h ⊢
  apply (mul_left_cancel₀ (pow_ne_zero 8 ht.ne'))
  linear_combination h

private lemma euler7 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    E (-q)*E (-(q^7))-E q*E (q^7) =
      2*q*E (q^4)*E (q^28) := by
  let t := q ^ ((1:ℝ)/24)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hq0 _
  have ht1 : t < 1 := by
    dsimp [t]
    exact Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have htq : t^24=q := by
    dsimp [t]
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 24) hq0.le (by decide))
  have h := euler7_t t ht0 ht1
  dsimp only at h
  rw [htq] at h
  exact h

private noncomputable def U (q : ℝ) := qPochR (-q) (q^2)
private noncomputable def V (q : ℝ) := qPochR q (q^2)
private noncomputable def W (q : ℝ) := qPochR (-(q^2)) (q^2)

private lemma UVW_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U q ∧ 0 < V q ∧ 0 < W q := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have h2 := Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  exact ⟨qPochR_pos _ _ (by simpa only [abs_neg] using hq) h2,
    qPochR_pos _ _ hq h2,
    qPochR_pos _ _ (by simpa only [abs_neg] using h2) h2⟩

private lemma uvw7 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    U q*U (q^7)-V q*V (q^7)=2*q*W q*W (q^7) := by
  have h7 := pow_pos h0 7
  have h71 := pow_lt_one₀ h0.le h1 (by decide : (7:ℕ) ≠ 0)
  have facts (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
      E (-z)=U z*E (z^2) ∧ E z=V z*E (z^2) ∧
      E (z^4)=W z*E (z^2) := by
    have hq : |z| < 1 := by simpa [abs_of_pos hz] using hz1
    have hn := qPochR_self_even_odd (-z) (by simpa only [abs_neg] using hq)
    rw [neg_sq] at hn
    have hp := qPochR_self_even_odd z hq
    have hw := qPochR_neg_mul_self (z^2)
      (Euler251Products.pow_abs_lt z hz hz1 2 (by decide))
    rw [show (z^2)^2=z^4 by ring] at hw
    exact ⟨hn,hp,hw.symm⟩
  obtain ⟨hn,hp,hw⟩ := facts q h0 h1
  obtain ⟨hn7,hp7,hw7⟩ := facts (q^7) h7 h71
  have h := euler7 q h0 h1
  rw [show q^28=(q^7)^4 by ring,hn,hp,hw,hn7,hp7,hw7] at h
  apply (mul_left_cancel₀ (mul_ne_zero
    (Euler251Products.E_ne q h0 h1 2 (by decide))
    (Euler251Products.E_ne (q^7) h7 h71 2 (by decide))))
  linear_combination h

private lemma realPoch_eq (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  have h := congrArg Complex.re (Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma theta_ratio_two (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q / thetaThree q =
      2*q^((1:ℝ)/4)*(W q/U q)^2 := by
  have h2 := Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  have h := UVW_pos q h0 h1
  rw [thetaTwo_product q h0 h1,thetaThree_product q h0 h1]
  simp only [realPoch_eq _ _ h2,U,W]
  have he := Euler251Products.E_ne q h0 h1 2 (by decide)
  change qPochR (q^2) (q^2) ≠ 0 at he
  have hu : qPochR (-q) (q^2) ≠ 0 := h.1.ne'
  field_simp [he,hu] <;> ring

private lemma theta_ratio_four (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaFour q / thetaThree q = (V q/U q)^2 := by
  have h2 := Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  have h := UVW_pos q h0 h1
  rw [thetaFour_product q h0 h1,thetaThree_product q h0 h1]
  simp only [realPoch_eq _ _ h2,U,V]
  have he := Euler251Products.E_ne q h0 h1 2 (by decide)
  change qPochR (q^2) (q^2) ≠ 0 at he
  have hu : qPochR (-q) (q^2) ≠ 0 := h.1.ne'
  field_simp [he,hu] <;> ring

private lemma K_sqrt (a : ℝ) (ha : 0 ≤ a) :
    completeEllipticK (Real.sqrt a)=K a := by
  simp only [completeEllipticK,K,Real.sq_sqrt ha]

private lemma nome_eq (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ellipticNome (Real.sqrt a)=nome a := by
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha]
  rw [ellipticNome,hc,K_sqrt a ha,K_sqrt (1-a) (sub_nonneg.mpr ha1)]
  unfold ratioNome nome
  congr 1
  ring

private lemma param_theta (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    let q := nome a
    0 < q ∧ q < 1 ∧
      a = (thetaTwo q/thetaThree q)^4 ∧
      1-a = (thetaFour q/thetaThree q)^4 := by
  dsimp only
  have hk0 := Real.sqrt_pos.mpr ha
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha.le ha1
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [nome_eq a ha.le ha1.le] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha.le).symm
      _ = _ := by rw [h.2.2.1]; unfold thetaModulus; ring
  · have hc := h.2.2.2.1
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl at hc
    rw [Real.sq_sqrt ha.le] at hc
    calc
      1-a = (Real.sqrt (1-a))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr ha1.le)).symm
      _ = _ := by rw [hc]; unfold thetaComplement; ring

private lemma root8 (x : ℝ) (hx : 0 ≤ x) :
    rp (x^8) (1/8)=x := by
  unfold rp
  first | exact (Real.pow_rpow_inv_natCast (n := 8) hx (by decide)) | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 8) hx (by decide)); simp only [one_div, Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 8) hx (by decide)); simp only [one_div, Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [one_div, Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (n := 8) hx (by decide))

private lemma degree7_AB (a b : ℝ) (h : Degree 7 a b) : A a b+B a b=1 := by
  rcases h with ⟨ha,ha1,hb,hb1,hn⟩
  obtain ⟨hq0,hq1,haa,hac⟩ := param_theta a ha ha1
  obtain ⟨_,_,hbb,hbc⟩ := param_theta b hb hb1
  rw [hn] at hbb hbc
  let q := nome a
  change 0 < q at hq0
  change q < 1 at hq1
  change a = (thetaTwo q/thetaThree q)^4 at haa
  change 1-a = (thetaFour q/thetaThree q)^4 at hac
  change b = (thetaTwo (q^7)/thetaThree (q^7))^4 at hbb
  change 1-b = (thetaFour (q^7)/thetaThree (q^7))^4 at hbc
  have h7 := pow_pos hq0 7
  have h71 := pow_lt_one₀ hq0.le hq1 (by decide : (7:ℕ) ≠ 0)
  have hu := UVW_pos q hq0 hq1
  have hv := UVW_pos (q^7) h7 h71
  let x := 2*q*(W q/U q)*(W (q^7)/U (q^7))
  let y := (V q/U q)*(V (q^7)/U (q^7))
  have hx : 0 < x := by
    dsimp [x]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hq0)
      (div_pos hu.2.2 hu.1)) (div_pos hv.2.2 hv.1)
  have hy : 0 < y := mul_pos (div_pos hu.2.1 hu.1) (div_pos hv.2.1 hv.1)
  have hxy : x+y=1 := by
    dsimp only [x,y]
    have he := uvw7 q hq0 hq1
    field_simp [hu.1.ne',hv.1.ne']
    linear_combination -he
  have hroot : q^((1:ℝ)/4)*(q^7)^((1:ℝ)/4)=q^2 := by
    have hpow : (q^7)^((1:ℝ)/4)=q^((7:ℝ)/4) := by
      rw [← Real.rpow_natCast q 7,← Real.rpow_mul hq0.le]
      congr 1 <;> norm_num
    rw [hpow,← Real.rpow_add hq0,show (1:ℝ)/4+7/4=2 by norm_num]
    simpa using (Real.rpow_natCast q 2)
  have ht : (thetaTwo q/thetaThree q)*
      (thetaTwo (q^7)/thetaThree (q^7))=x^2 := by
    rw [theta_ratio_two q hq0 hq1,theta_ratio_two (q^7) h7 h71]
    dsimp only [x]
    calc
      _ = 4*(q^((1:ℝ)/4)*(q^7)^((1:ℝ)/4))*
          (W q/U q)^2*(W (q^7)/U (q^7))^2 := by ring
      _ = _ := by rw [hroot]; ring
  have hf : (thetaFour q/thetaThree q)*
      (thetaFour (q^7)/thetaThree (q^7))=y^2 := by
    rw [theta_ratio_four q hq0 hq1,theta_ratio_four (q^7) h7 h71]
    dsimp only [y]
    ring
  have hab : a*b=x^8 := by
    rw [haa,hbb,← mul_pow,ht]
    ring
  have hcd : (1-a)*(1-b)=y^8 := by
    rw [hac,hbc,← mul_pow,hf]
    ring
  unfold A B
  rw [hab,hcd,root8 x hx.le,root8 y hy.le]
  exact hxy

/-- Entry 17.3.14: `e17314` holds for all parameters. -/
theorem entry_17_3_14 (a b : ℝ) : RNotes.PartI.Chapter17.e17314 a b := by
  intro h
  have hsum := degree7_AB a b h
  rcases h with ⟨ha,ha1,hb,hb1,_⟩
  let x := A a b
  let y := B a b
  change x+y=1 at hsum
  have hp : 0 ≤ a*b := mul_nonneg ha.le hb.le
  have hq : 0 ≤ (1-a)*(1-b) :=
    mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le)
  have hx : 0 ≤ x := Real.rpow_nonneg hp _
  have hy : 0 ≤ y := Real.rpow_nonneg hq _
  have hx8 : x^8=a*b := by
    dsimp [x,A,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 8) hp (by decide))
  have hy8 : y^8=(1-a)*(1-b) := by
    dsimp [y,B,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 8) hq (by decide))
  have hc : C a b=x*y := by
    unfold C rp
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring]
    change ((a*b)*((1-a)*(1-b))) ^ ((1:ℝ)/8) =
      (a*b) ^ ((1:ℝ)/8) * ((1-a)*(1-b)) ^ ((1:ℝ)/8)
    exact Real.mul_rpow hp hq
  have hsx : Real.sqrt (a*b)=x^4 := by
    rw [← hx8,show x^8=(x^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hsy : Real.sqrt ((1-a)*(1-b))=y^4 := by
    rw [← hy8,show y^8=(y^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hs : (1+x^4+y^4)/2=(x+y-x*y)^2 := by
    have hyx : y=1-x := by linarith
    rw [hyx]
    ring
  have hnon : 0 ≤ x+y-x*y := by
    have hy1 : y ≤ 1 := by linarith
    have hm := mul_nonneg hx (sub_nonneg.mpr hy1)
    nlinarith only [hm,hy]
  change S a b=x+y-C a b
  rw [S,hc,hsx,hsy,hs,Real.sqrt_sq hnon]

end RNotes.PartI.Chapter17.Entry_17_3_14


