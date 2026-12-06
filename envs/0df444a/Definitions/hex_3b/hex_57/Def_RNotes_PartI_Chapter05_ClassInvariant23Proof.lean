-- Prove2me | Definitions.hex_3b.hex_57.Def_RNotes_PartI_Chapter05_ClassInvariant23Proof
-- name    : RNotes_PartI_Chapter05_ClassInvariant23Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:16:56.181403+00:00
-- url     : https://prove2.me/theorems/3b57f021-dcfd-5b25-97eb-fc1e0357746f
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariant23Proof
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariant23Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 85 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariant23Proof of the rnote repository at 70aab5fc.

import Definitions.hex_6b.hex_a6.Def_RNotes_PartI_Chapter02_AlgebraicReciprocity
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Degree 23: the signed pentagonal dissection of x^2+23*y^2.
The proof uses the already proved eta inversion, not a Sturm bound
or an assumed special value.
-/

namespace RNotes.PartI.Chapter05.ClassInvariant23Proof

open Filter Topology
open RNotes.PartI.Chapter02
open scoped BigOperators

private abbrev Pair := ℤ × ℤ
private def N (p : Pair) : ℤ := p.1^2 + 23*p.2^2
private def L (p : Pair) : Prop := p.1%6=1 ∧ p.2%6=1
private def sg (s : Bool) : ℤ := if s then 1 else -1
private def ap (s : Bool) (p : Pair) : Prop := L p ∧ (p.1-sg s*p.2)%8=0
private def bp (s : Bool) (p : Pair) : Prop := L p ∧ (p.1-3*sg s*p.2)%8=0
private def hp (s : Bool) (p : Pair) : Prop := L p ∧ (p.1-sg s*p.2)%4=0
private def mid (s : Bool) (p : Pair) : Prop :=
  p.1%3=1 ∧ p.2%3=1 ∧ (p.1+3*sg s*p.2)%8=4
private def mid1 (s : Bool) (p : Pair) : Prop := mid s p ∧ p.1%2=1
private def mid2 (s : Bool) (p : Pair) : Prop := mid s p ∧ p.1%4=2
private def mid4 (s : Bool) (p : Pair) : Prop := mid s p ∧ p.1%4=0
private def cp (p : Pair) : Prop := p.1%3=1 ∧ p.2%3=1 ∧ (p.1+p.2)%2=1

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
  ((3*sg s*p.1+23*p.2)/8,(-p.1+3*sg s*p.2)/8)
private def up (s : Bool) (p : Pair) : Pair :=
  ((3*sg s*p.1-23*p.2)/4,(p.1+3*sg s*p.2)/4)

private lemma up_mem (s : Bool) (p : Pair) (h : mid s p) : bp s (up s p) := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid, bp, L, up, sg] at * <;> omega

private lemma down_mem (s : Bool) (p : Pair) (h : bp s p) : mid s (down s p) := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid, bp, L, down, sg] at * <;> omega

private lemma down_up (s : Bool) (p : Pair) (h : mid s p) : down s (up s p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid, down, up, sg] at * <;> omega

private lemma up_down (s : Bool) (p : Pair) (h : bp s p) : up s (down s p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [bp,L,down,up,sg] at * <;> omega

private lemma N_up (s : Bool) (p : Pair) (h : mid s p) : N (up s p)=2*N p := by
  have hx : 4*(up s p).1=3*sg s*p.1-23*p.2 := by
    rcases p with ⟨x,y⟩
    cases s <;> simp [mid,up,sg] at * <;> omega
  have hy : 4*(up s p).2=p.1+3*sg s*p.2 := by
    rcases p with ⟨x,y⟩
    cases s <;> simp [mid,up,sg] at * <;> omega
  have hx2 := congrArg (fun z : ℤ => z^2) hx
  have hy2 := congrArg (fun z : ℤ => z^2) hy
  cases s <;> simp [sg,N] at hx2 hy2 ⊢ <;> nlinarith only [hx2,hy2]

private lemma raw_bp_mid (s : Bool) (t : ℝ) :
    raw (bp s) t = raw (mid s) (t^2) :=
  raw_map (bp s) (mid s) t 2 (up s) (down s) (up_mem s) (down_mem s)
    (down_up s) (up_down s) (by intro p h; simpa using N_up s p h)

private lemma mid1_iff (s : Bool) (p : Pair) : mid1 s p ↔ ap s p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [mid1,mid,ap,L,sg] <;> omega

private def scale (d : ℤ) (p : Pair) : Pair := (d*p.1,d*p.2)
private def unscale2 (p : Pair) : Pair := (-(p.1/2),-(p.2/2))
private def unscale4 (p : Pair) : Pair := (p.1/4,p.2/4)

private lemma raw_mid1 (s : Bool) (t : ℝ) : raw (mid1 s) t = raw (ap s) t := by
  have h : mid1 s = ap s := funext (fun p => propext (mid1_iff s p))
  rw [h]

private lemma raw_mid2 (s : Bool) (t : ℝ) : raw (mid2 s) t = raw (hp (!s)) (t^4) := by
  apply raw_map (mid2 s) (hp (!s)) t 4 (scale (-2)) unscale2
  · rintro ⟨x,y⟩ h
    cases s <;> simp [mid2,mid,hp,L,scale,sg] at * <;> omega
  · rintro ⟨x,y⟩ h
    cases s <;> simp [mid2,mid,hp,L,unscale2,sg] at * <;> omega
  · rintro ⟨x,y⟩ h
    simp [scale,unscale2] <;> omega
  · rintro ⟨x,y⟩ h
    cases s <;> simp [mid2,mid,scale,unscale2,sg] at * <;> omega
  · intro p h
    simp [N,scale] <;> ring

private lemma raw_mid4 (s : Bool) (t : ℝ) : raw (mid4 s) t = raw cp (t^16) := by
  apply raw_map (mid4 s) cp t 16 (scale 4) unscale4
  · rintro ⟨x,y⟩ h
    cases s <;> simp [mid4,mid,cp,scale,sg] at * <;> omega
  · rintro ⟨x,y⟩ h
    cases s <;> simp [mid4,mid,cp,unscale4,sg] at * <;> omega
  · rintro ⟨x,y⟩ h
    simp [scale,unscale4] <;> omega
  · rintro ⟨x,y⟩ h
    cases s <;> simp [mid4,mid,scale,unscale4,sg] at * <;> omega
  · intro p h
    simp [N,scale] <;> ring

private lemma mid_split (s : Bool) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    raw (mid s) t = raw (mid1 s) t + raw (mid2 s) t + raw (mid4 s) t := by
  have h₁ := raw_split (mid s) (mid1 s) (fun p => mid2 s p ∨ mid4 s p) t ht ht1
    (by
      intro p
      by_cases h : mid s p
      · simp only [mid1, mid2, mid4, h, true_and, true_iff]
        omega
      · simp [mid1, mid2, mid4, h])
    (by intro p; unfold mid1 mid2 mid4; omega)
  have h₂ := raw_split (fun p => mid2 s p ∨ mid4 s p) (mid2 s) (mid4 s) t ht ht1
    (by intro p; rfl)
    (by intro p; unfold mid2 mid4; omega)
  rw [h₁,h₂]
  ring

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
private noncomputable def defect (t : ℝ) : ℝ := bdiff t + signedL (t^2) + signedL (t^4)

private lemma bp_split (s : Bool) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    raw (bp s) t = raw (ap s) (t^2) + raw (hp (!s)) (t^8) + raw cp (t^32) := by
  rw [raw_bp_mid, mid_split s (t^2) (by positivity) (pow_lt_one₀ ht.le ht1 (by decide)),
    raw_mid1, raw_mid2, raw_mid4]
  simp only [← pow_mul] <;> norm_num

private lemma defect_step (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    defect t = defect (t^2) := by
  have h8 := hp_split (t^8) (by positivity) (pow_lt_one₀ ht.le ht1 (by decide))
  have hb : bdiff t = -signedL (t^2) + bdiff (t^2) + signedL (t^8) := by
    unfold bdiff signedL
    rw [bp_split false t ht ht1, bp_split true t ht ht1]
    simp only [Bool.not_false, Bool.not_true]
    rw [h8.1,h8.2]
    ring
  unfold defect
  rw [hb]
  simp only [← pow_mul]
  norm_num
  ring

private lemma L_pos (p : Pair) (h : L p) : 0 < N p := by
  have hx : p.1 ≠ 0 := by unfold L at h; omega
  unfold N
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (by positivity)

private lemma raw_lim (P : Pair → Prop) (hP : ∀ p, P p → L p)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hb : ∀ n, 0 ≤ u n ∧ u n ≤ t) :
    Tendsto (fun n => raw P (u n)) atTop (𝓝 0) := by
  have hsum : Summable (fun p : {p // P p} => w t p.val) :=
    (w_sum t ht ht1).comp_injective Subtype.val_injective
  have hterm (p : {p // P p}) : Tendsto (fun n => w (u n) p.val) atTop (𝓝 0) := by
    have hpos := L_pos p.val (hP p.val p.property)
    have hne : (N p.val).toNat ≠ 0 := by omega
    simpa [w,zero_pow hne] using hu.pow (N p.val).toNat
  have hbound : ∀ᶠ n in atTop, ∀ p : {p // P p}, ‖w (u n) p.val‖ ≤ w t p.val :=
    Filter.Eventually.of_forall (fun n p => by
      rw [w,w,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hb n).1 _)]
      exact pow_le_pow_left₀ (hb n).1 (hb n).2 _)
  simpa [raw] using tendsto_tsum_of_dominated_convergence hsum hterm hbound

private lemma signed_lim (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hb : ∀ n, 0 ≤ u n ∧ u n ≤ t) :
    Tendsto (fun n => signedL (u n)) atTop (𝓝 0) := by
  have hA (s : Bool) := raw_lim (ap s) (fun p h => h.1) t ht ht1 u hu hb
  have hB (s : Bool) := raw_lim (bp s) (fun p h => h.1) t ht ht1 u hu hb
  simpa [signedL] using ((hA true).sub (hA false)).add ((hB false).sub (hB true))

private lemma defect_zero (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : defect t=0 := by
  let u : ℕ → ℝ := fun n => t^(2^n:ℕ)
  have hpow : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).comp hpow
  have hb (n : ℕ) : 0 ≤ u n ∧ u n ≤ t := by
    refine ⟨by dsimp [u]; positivity, ?_⟩
    have hn : 1 ≤ (2:ℕ)^n := by
      have hpos : 0 < (2:ℕ)^n := pow_pos (by decide) n
      omega
    simpa [u] using pow_anti t ht.le ht1.le hn
  have hbpow (d : ℕ) (hd : 1 ≤ d) (n : ℕ) : 0 ≤ (u n)^d ∧ (u n)^d ≤ t := by
    refine ⟨pow_nonneg (hb n).1 _, ?_⟩
    have := pow_anti (u n) (hb n).1 ((hb n).2.trans ht1.le) hd
    exact (by simpa only [pow_one] using this : (u n)^d ≤ u n).trans (hb n).2
  have hB (s : Bool) := raw_lim (bp s) (fun p h => h.1) t ht.le ht1 u hu hb
  have h₂ := signed_lim t ht.le ht1 (fun n => (u n)^2)
    (by simpa using hu.pow 2) (hbpow 2 (by decide))
  have h₄ := signed_lim t ht.le ht1 (fun n => (u n)^4)
    (by simpa using hu.pow 4) (hbpow 4 (by decide))
  have hlim : Tendsto (fun n => defect (u n)) atTop (𝓝 0) := by
    simpa [defect,bdiff] using (((hB false).sub (hB true)).add h₂).add h₄
  have he (n : ℕ) : defect (u n)=defect t := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hs : u (n+1)=(u n)^2 := by simp [u,pow_succ,pow_mul]
      rw [hs,← defect_step (u n) (by dsimp [u]; positivity) ((hb n).2.trans_lt ht1),ih]
  simp_rw [he] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm

/-! Transport the lattice sums to Euler's bilateral pentagonal series. -/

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
      (-1:ℝ)^((m+(if flip then pent m else 0))+(n+(if flip then 23*pent n else 0)))*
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
      t^24*(term (base flip t) m*term ((base flip t)^23) n) := by
  have hN : N (6*m+1,6*n+1)=24+24*pent m+24*23*pent n := by
    simp [N]
    nlinarith only [pent_twice m,pent_twice n]
  have h₁ := term_at flip t 1 m
  have h₁' : term (base flip t) m =
      (-1:ℝ)^(m+(if flip then pent m else 0))*t^(24*pent m) := by simpa using h₁
  have h24 : t ^ (24 : ℤ) = t ^ (24 : ℕ) := by
    simpa only [show ((24 : ℕ) : ℤ) = (24 : ℤ) by decide] using
      (zpow_natCast t 24)
  have h23 : ((23 : ℕ) : ℤ) = (23 : ℤ) := by decide
  rw [weighted_sign,w_zpow,h₁',term_at flip t 23 n]
  rw [hN,zpow_add₀ ht.ne',zpow_add₀ ht.ne',zpow_add₀ (by norm_num : (-1:ℝ)≠0)]
  simp only [h24,h23] <;> ring

private lemma signed_products (flip : Bool) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (if flip then signedNeg t else signedL t) =
      t^24*(E (base flip t)*E ((base flip t)^23)) := by
  have hbase : |base flip t|<1 := by
    cases flip <;> simp [base,abs_of_pos (pow_pos ht _),pow_lt_one₀ ht.le ht1 (by decide : (24:ℕ)≠0)]
  have hbase0 : base flip t≠0 := by
    cases flip <;> simp [base,(pow_ne_zero 24 ht.ne')]
  have h23 : |(base flip t)^23|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hbase (by decide)
  have hprod : E (base flip t)*E ((base flip t)^23) =
      ∑' p : Pair, term (base flip t) p.1*term ((base flip t)^23) p.2 := by
    rw [E_series _ hbase hbase0,E_series _ h23 (pow_ne_zero _ hbase0)]
    exact tsum_mul_tsum_of_summable_norm (term_norm_sum _ hbase) (term_norm_sum _ h23)
  calc
    _ = ∑' p : Pair, weighted flip t p := (weighted_sum flip t ht.le ht1).symm
    _ = ∑' p : {p : Pair // L p}, weighted flip t p.val := (weighted_subtype flip t).symm
    _ = ∑' p : Pair, weighted flip t (6*p.1+1,6*p.2+1) := (lat.tsum_eq _).symm
    _ = ∑' p : Pair, t^24*(term (base flip t) p.1*term ((base flip t)^23) p.2) :=
      tsum_congr (fun p => weight_term flip t ht p.1 p.2)
    _ = _ := by rw [tsum_mul_left,← hprod]

/-- Exact degree-23 Euler-product equation, with q=t^24. -/
private lemma euler23 (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    let q := t^24
    E (-q)*E (-(q^23))-E q*E (q^23) =
      2*q*E (q^2)*E (q^46)+2*q^3*E (q^4)*E (q^92) := by
  dsimp only
  have h₁ := signed_products false t ht ht1
  have h₂ := signed_products true t ht ht1
  have h₃ := signed_products false (t^2) (by positivity) (pow_lt_one₀ ht.le ht1 (by decide))
  have h₄ := signed_products false (t^4) (by positivity) (pow_lt_one₀ ht.le ht1 (by decide))
  simp only [base,Bool.false_eq_true,if_false,if_true] at h₁ h₂ h₃ h₄
  have hodd : (-(t^24))^23= -((t^24)^23) := by ring
  rw [hodd] at h₂
  have hD := defect_zero t ht ht1
  have h : signedNeg t-signedL t=2*signedL (t^2)+2*signedL (t^4) := by
    unfold defect bdiff at hD
    unfold signedNeg signedL at *
    linarith
  rw [h₁,h₂,h₃,h₄] at h
  simp only [← pow_mul] at h ⊢
  norm_num at h ⊢
  have hn : t^24≠0 := pow_ne_zero _ ht.ne'
  apply (mul_left_cancel₀ hn)
  linear_combination h

/-! Normalize by eta, and use the real inversion already in the repository. -/

local notation "qN" => AlgebraicReciprocity.q
local notation "F" => AlgebraicReciprocity.F
local notation "H" => AlgebraicReciprocity.H

private lemma nome_small (a : ℝ) (ha : 0 < a) : 0 < qN a ∧ qN a < 1 := by
  unfold AlgebraicReciprocity.q
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ha)⟩

private lemma nome_pow (a : ℝ) (d : ℕ) : (qN a)^d=qN ((d:ℝ)*a) := by
  unfold AlgebraicReciprocity.q
  rw [← Real.exp_nat_mul]
  congr 1 <;> ring

private lemma F_scale (a : ℝ) (d : ℕ) :
    F ((d:ℝ)*a)=Real.exp (-Real.pi*(d:ℝ)*a/24)*E (-((qN a)^d)) := by
  unfold AlgebraicReciprocity.F f E
  rw [← nome_pow]
  congr 1 <;> ring

private lemma H_scale (a : ℝ) (d : ℕ) :
    H ((d:ℝ)*a/2)=Real.exp (-Real.pi*(d:ℝ)*a/24)*E ((qN a)^d) := by
  unfold AlgebraicReciprocity.H E
  rw [show 2*((d:ℝ)*a/2)=(d:ℝ)*a by ring,← nome_pow]
  congr 1 <;> ring

private lemma exp_pair (a : ℝ) (d : ℕ) :
    Real.exp (-Real.pi*(d:ℝ)*a/24)*Real.exp (-Real.pi*((23*d:ℕ):ℝ)*a/24)=(qN a)^d := by
  unfold AlgebraicReciprocity.q
  rw [← Real.exp_add,← Real.exp_nat_mul]
  push_cast
  congr 1 <;> ring

private lemma H_pair (a : ℝ) (d : ℕ) :
    H ((d:ℝ)*a/2)*H (((23*d:ℕ):ℝ)*a/2) =
      (qN a)^d*(E ((qN a)^d)*E ((qN a)^(23*d))) := by
  rw [H_scale,H_scale]
  calc
    _ = (Real.exp (-Real.pi*(d:ℝ)*a/24)*Real.exp (-Real.pi*((23*d:ℕ):ℝ)*a/24))*
      (E ((qN a)^d)*E ((qN a)^(23*d))) := by ring
    _ = _ := by rw [exp_pair]

private lemma eta23 (a : ℝ) (ha : 0 < a) :
    F a*F (23*a)=H (a/2)*H (23*a/2)+2*H a*H (23*a)+2*H (2*a)*H (2*(23*a)) := by
  let t := Real.exp (-Real.pi*a/24)
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := by dsimp [t]; apply Real.exp_lt_one_iff.mpr; nlinarith [Real.pi_pos,mul_pos Real.pi_pos ha]
  have htq : t^24=qN a := by
    dsimp [t,AlgebraicReciprocity.q]
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have he := euler23 t ht ht1
  dsimp only at he
  rw [htq] at he
  have f₁ := F_scale a 1
  have f₂ := F_scale a 23
  simp only [Nat.cast_one, one_mul, pow_one,
    show ((23 : ℕ) : ℝ) = (23 : ℝ) by norm_num] at f₁ f₂
  have hF : F a*F (23*a)=qN a*(E (-(qN a))*E (-((qN a)^23))) := by
    rw [f₁,f₂]
    have h : Real.exp (-Real.pi*a/24)*Real.exp (-Real.pi*23*a/24)=qN a := by
      unfold AlgebraicReciprocity.q
      rw [← Real.exp_add]
      congr 1 <;> ring
    calc
      _ = (Real.exp (-Real.pi*a/24)*Real.exp (-Real.pi*23*a/24))*
        (E (-(qN a))*E (-((qN a)^23))) := by ring
      _ = _ := by rw [h]
  have h₁ := H_pair a 1
  have h₂ := H_pair a 2
  have h₄ := H_pair a 4
  norm_num at h₁ h₂ h₄
  have h₂' : H a*H (23*a) = (qN a)^2*(E ((qN a)^2)*E ((qN a)^46)) := by
    convert h₂ using 2 <;> (try rfl) <;> ring
  have h₄' : H (2*a)*H (2*(23*a)) = (qN a)^4*(E ((qN a)^4)*E ((qN a)^92)) := by
    convert h₄ using 2 <;> (try rfl) <;> ring
  calc
    _ = qN a*(E (-(qN a))*E (-((qN a)^23))) := hF
    _ = qN a*(E (qN a)*E ((qN a)^23))+
        2*((qN a)^2*(E ((qN a)^2)*E ((qN a)^46)))+
        2*((qN a)^4*(E ((qN a)^4)*E ((qN a)^92))) := by
          linear_combination (qN a)*he
    _ = _ := by rw [← h₁,← h₂',← h₄']; ring

private lemma E_three (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    E (-q)*E q*E (q^4)=(E (q^2))^3 := by
  have hq : |q|<1 := by simpa [abs_of_pos h0] using h1
  have hnq : |-q|<1 := by simpa using hq
  have hq2 : |q^2|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hq (by decide)
  have hA := qPochR_self_even_odd q hq
  have hB := qPochR_self_even_odd (-q) hnq
  have hC := qPochR_self_even_odd (q^2) hq2
  rw [neg_sq] at hB
  rw [show (q^2)^2=q^4 by ring] at hC
  have hm : qPochR q (q^2)*qPochR (-q) (q^2)=qPochR (q^2) (q^4) := by
    unfold qPochR
    rw [← (qPochR_multipliable q (q^2) hq2).tprod_mul (qPochR_multipliable (-q) (q^2) hq2)]
    apply tprod_congr
    intro n
    rw [show q^4=(q^2)^2 by ring, ← pow_mul (q^2) 2 n,
      Nat.mul_comm 2 n, pow_mul (q^2) n 2]
    ring
  change E q=qPochR q (q^2)*E (q^2) at hA
  change E (-q)=qPochR (-q) (q^2)*E (q^2) at hB
  change E (q^2)=qPochR (q^2) (q^4)*E (q^4) at hC
  calc
    _ = (qPochR q (q^2)*qPochR (-q) (q^2))*E (q^2)^2*E (q^4) := by rw [hA,hB]; ring
    _ = _ := by rw [hm]; linear_combination -(E (q^2)^2)*hC

private lemma F_H (a : ℝ) (ha : 0 < a) : F a*H (a/2)*H (2*a)=H a^3 := by
  have f₁ := F_scale a 1
  have h₁ := H_scale a 1
  have h₂ := H_scale a 2
  have h₄ := H_scale a 4
  simp only [Nat.cast_one, one_mul, pow_one,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
    show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at f₁ h₁ h₂ h₄
  have h₂' : H a=Real.exp (-Real.pi*2*a/24)*E ((qN a)^2) := by
    rw [show (2 : ℝ)*a/2=a by ring] at h₂
    exact h₂
  have h₄' : H (2*a)=Real.exp (-Real.pi*4*a/24)*E ((qN a)^4) := by
    rw [show (4 : ℝ)*a/2=2*a by ring] at h₄
    exact h₄
  rw [f₁,h₁,h₂',h₄']
  calc
    _ = (Real.exp (-Real.pi*a/24)*Real.exp (-Real.pi*a/24)*Real.exp (-Real.pi*4*a/24))*
      (E (-(qN a))*E (qN a)*E ((qN a)^4)) := by ring
    _ = _ := by
      rw [E_three _ (nome_small a ha).1 (nome_small a ha).2,mul_pow]
      congr 1
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul]
      congr 1 <;> ring

private lemma sqrt23_pos : 0 < Real.sqrt 23 := Real.sqrt_pos.2 (by norm_num)

private lemma cubic_FH :
    let r := Real.sqrt 23
    F r^3=2*F r*H r^2+2*Real.sqrt 2*H r^3 := by
  let r := Real.sqrt 23
  let a := 1/r
  have hr : 0 < r := sqrt23_pos
  have ha : 0 < a := one_div_pos.mpr hr
  have hr2 : r^2=23 := Real.sq_sqrt (by norm_num)
  have h23 : 23*a=r := by
    dsimp [a]
    field_simp [hr.ne']
    nlinarith [hr2]
  have hF : F a=Real.sqrt r*F r := AlgebraicReciprocity.F_inversion r hr
  have hH : H a=Real.sqrt r*H r := AlgebraicReciprocity.H_inversion r hr
  have hh : H (a/2)=Real.sqrt (2*r)*H (2*r) := by
    have h := AlgebraicReciprocity.H_inversion (2*r) (by positivity)
    have he : 1/(2*r)=a/2 := by dsimp [a]; field_simp [hr.ne'] <;> ring
    rwa [he] at h
  have hd : H (2*a)=Real.sqrt (r/2)*H (r/2) := by
    have h := AlgebraicReciprocity.H_inversion (r/2) (by positivity)
    have he : 1/(r/2)=2*a := by dsimp [a]; field_simp [hr.ne'] <;> ring
    rwa [he] at h
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hhalf : Real.sqrt (r/2)=Real.sqrt 2*Real.sqrt r/2 := by
    rw [Real.sqrt_div hr.le]
    apply (div_eq_iff hs0).2
    calc
      Real.sqrt r = Real.sqrt r * ((Real.sqrt 2)^2 / 2) := by rw [hs] <;> ring
      _ = (Real.sqrt 2*Real.sqrt r/2)*Real.sqrt 2 := by ring
  have he := eta23 a ha
  rw [h23,hF,hH,hh,hd,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),hhalf] at he
  have hx : Real.sqrt r*(F r^2-2*H r^2-2*Real.sqrt 2*H (r/2)*H (2*r))=0 := by
    linear_combination he
  have hR := (mul_eq_zero.mp hx).resolve_left (Real.sqrt_pos.2 hr).ne'
  have hprod := F_H r hr
  change F r^3=2*F r*H r^2+2*Real.sqrt 2*H r^3
  linear_combination F r*hR+2*Real.sqrt 2*hprod

/-- The actual real product at the nome exp(-pi sqrt(23)). -/
theorem value23 :
    let r := Real.sqrt 23
    let q := qN r
    let x := Real.sqrt 2*Real.exp (-Real.pi*r/24)*
      (RNotes.qPochhammerInfinity (q:ℂ) (-(q:ℂ))).re
    x^3+x^2-1=0 := by
  let r := Real.sqrt 23
  let q := qN r
  have hr : 0 < r := sqrt23_pos
  have hq : 0 < q ∧ q < 1 := nome_small r hr
  have hqabs : |-q|<1 := by simpa [abs_of_pos hq.1] using hq.2
  have hF : F r≠0 := (AlgebraicReciprocity.F_pos hr).ne'
  have hc := congrArg Complex.re (Euler251Products.poch_cast q (-q) hqabs)
  simp only [Complex.ofReal_re,Complex.ofReal_neg] at hc
  have hp := qPochR_neg_mul_self (-q) hqabs
  rw [neg_neg,neg_sq] at hp
  change qPochR q (-q)*E (-q)=E (q^2) at hp
  let x := Real.sqrt 2*Real.exp (-Real.pi*r/24)*
    (RNotes.qPochhammerInfinity (q:ℂ) (-(q:ℂ))).re
  have hx : x=Real.sqrt 2*H r/F r := by
    apply (eq_div_iff hF).2
    have hf := F_scale r 1
    have hh := H_scale r 2
    simp only [Nat.cast_one, one_mul, mul_one, pow_one,
      show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hf hh
    have hh' : H r=Real.exp (-Real.pi*r/12)*E (q^2) := by
      rw [show (2 : ℝ)*r/2=r by ring,
        show -Real.pi*2*r/24=-Real.pi*r/12 by ring] at hh
      exact hh
    have hExp : Real.exp (-Real.pi*r/24)*Real.exp (-Real.pi*r/24)=Real.exp (-Real.pi*r/12) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [x]
    rw [← hc,hf,hh']
    change Real.sqrt 2*Real.exp (-Real.pi*r/24)*qPochR q (-q)*
      (Real.exp (-Real.pi*r/24)*E (-q))=_
    calc
      _ = Real.sqrt 2*(Real.exp (-Real.pi*r/24)*Real.exp (-Real.pi*r/24))*
        (qPochR q (-q)*E (-q)) := by ring
      _ = _ := by rw [hExp,hp]; exact mul_assoc _ _ _
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have ht₂ : (Real.sqrt 2*H r)^2=2*H r^2 := by rw [mul_pow,hs]
  have ht₃ : (Real.sqrt 2*H r)^3=2*Real.sqrt 2*H r^3 := by
    rw [pow_succ,ht₂]; ring
  have hcube : F r^3=2*F r*H r^2+2*Real.sqrt 2*H r^3 := cubic_FH
  change x^3+x^2-1=0
  rw [hx,div_pow,div_pow,ht₃,ht₂]
  calc
    _ = (2*Real.sqrt 2*H r^3+2*F r*H r^2-F r^3)/F r^3 := by field_simp [hF] <;> ring
    _ = 0 := by rw [hcube]; ring

end RNotes.PartI.Chapter05.ClassInvariant23Proof


