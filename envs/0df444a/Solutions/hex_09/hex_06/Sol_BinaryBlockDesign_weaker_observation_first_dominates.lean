-- Prove2me | solution 1 for BinaryBlockDesign.weaker_observation_first_dominates
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:17:52.638697+00:00
-- url     : https://prove2.me/submissions/7c23430d-1c04-48a7-840e-79b84a5690e7

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private def one (h k y : ℝ) := max (h*y) (k*(1-y)) + max (h*(1-y)) (k*y)
private def br (h k u y : ℝ) := max (one h k y+(h+k)*u) (max h k+(h+k)*one u (1-u) y)
private def val (t u x y : ℝ) := br (t*x) ((1-t)*(1-x)) u y + br (t*(1-x)) ((1-t)*x) u y
private def twice (t x y : ℝ) := one (t*x) ((1-t)*(1-x)) y + one (t*(1-x)) ((1-t)*x) y
private def agree (t x : ℝ) := t*x+(1-t)*(1-x)
private def disagree (t x : ℝ) := t*(1-x)+(1-t)*x
private abbrev prob (x : ℝ) := 1/2 ≤ x ∧ x ≤ 1

private lemma binary (h k y : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) (hy : prob y) :
    one h k y = max (max h k) ((h+k)*y) := by
  obtain ⟨hy,_⟩ := hy
  have small : (h+k)*(1-y) ≤ (h+k)*y := by nlinarith [mul_nonneg (add_nonneg hh hk) (show 0≤2*y-1 by linarith)]
  unfold one
  apply le_antisymm
  · have l := le_trans (le_max_left h k) (le_max_left (max h k) ((h+k)*y))
    have r := le_trans (le_max_right h k) (le_max_left (max h k) ((h+k)*y))
    have w := le_max_right (max h k) ((h+k)*y)
    rcases le_total (h*y) (k*(1-y)) with p|p <;> rcases le_total (h*(1-y)) (k*y) with q|q <;>
      (first | rw [max_eq_left p] | rw [max_eq_right p]) <;>
      (first | rw [max_eq_left q] | rw [max_eq_right q]) <;> nlinarith only [l,r,w,small]
  · apply max_le
    · apply max_le
      · nlinarith only [le_max_left (h*y) (k*(1-y)), le_max_left (h*(1-y)) (k*y)]
      · nlinarith only [le_max_right (h*y) (k*(1-y)), le_max_right (h*(1-y)) (k*y)]
    · nlinarith only [le_max_left (h*y) (k*(1-y)), le_max_right (h*(1-y)) (k*y)]

private lemma prior {u y : ℝ} (hu : prob u) (hy : prob y) : one u (1-u) y = max u y := by
  obtain ⟨a,b⟩ := hu
  rw [binary _ _ _ (by linarith) (by linarith) hy, max_eq_left (show 1-u≤u by linarith),
    show u+(1-u)=1 by ring, one_mul]

private lemma twice_symm (t x y : ℝ) : twice t x y = twice t y x := by
  unfold twice one
  ring_nf

private lemma masses (t x : ℝ) : agree t x+disagree t x=1 := by unfold agree disagree;ring
private lemma data_pos {t x : ℝ} (ht : prob t) (hx : prob x) :
    0 ≤ t*x ∧ 0 ≤ (1-t)*(1-x) ∧ 0 ≤ t*(1-x) ∧ 0 ≤ (1-t)*x := by
  obtain ⟨t0,t1⟩ := ht; obtain ⟨x0,x1⟩ := hx
  have tv : 0 ≤ t := by linarith
  have xv : 0 ≤ x := by linarith
  exact ⟨mul_nonneg tv xv,mul_nonneg (by linarith) (by linarith),mul_nonneg tv (by linarith),mul_nonneg (by linarith) xv⟩

private lemma keep (t u x y : ℝ) : twice t x y + u ≤ val t u x y := by
  have l := le_max_left (one (t*x) ((1-t)*(1-x)) y+agree t x*u) (max (t*x) ((1-t)*(1-x))+agree t x*one u (1-u) y)
  have r := le_max_left (one (t*(1-x)) ((1-t)*x) y+disagree t x*u) (max (t*(1-x)) ((1-t)*x)+disagree t x*one u (1-u) y)
  unfold val br twice
  unfold agree at l; unfold disagree at r
  nlinarith only [l,r]

private lemma frozen_branch {h k u y : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hu : prob u) (hy : prob y) (ord : y ≤ u) : br h k u y=one h k y+(h+k)*u := by
  unfold br; rw [prior hu hy,max_eq_left ord,max_eq_left]
  apply add_le_add_left; rw [binary _ _ _ hh hk hy]; exact le_max_left ..

private lemma fixed {t u x y : ℝ} (ht : prob t) (hu : prob u) (hx : prob x) (hy : prob y) (ord : y ≤ u) : val t u x y=twice t x y+u := by
  obtain ⟨h,k,H,K⟩ := data_pos ht hx
  unfold val twice;rw [frozen_branch h k hu hy ord,frozen_branch H K hu hy ord];ring

private lemma posMass {t x y : ℝ} (ht : prob t) (hx : prob x) (hy : prob y) (cmp : y ≤ max t x) :
    max (t*x) ((1-t)*(1-x)) = t*x ∧ one (t*x) ((1-t)*(1-x)) y = t*x := by
  obtain ⟨h,k,_,_⟩ := data_pos ht hx
  obtain ⟨tt,t1⟩ := ht;obtain ⟨xx,x1⟩ := hx
  have ord : (1-t)*(1-x) ≤ t*x := by nlinarith
  refine ⟨max_eq_left ord,?_⟩
  rw [binary _ _ _ h k hy,max_eq_left ord,max_eq_left]
  have a : (t*x+(1-t)*(1-x))*t ≤ t*x := by nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr t1)) (show 0≤2*x-1 by linarith)]
  have b : (t*x+(1-t)*(1-x))*x ≤ t*x := by nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr x1)) (show 0≤2*t-1 by linarith)]
  rcases le_total t x with w|w
  · rw [max_eq_right w] at cmp;exact (mul_le_mul_of_nonneg_left cmp (add_nonneg h k)).trans b
  · rw [max_eq_left w] at cmp;exact (mul_le_mul_of_nonneg_left cmp (add_nonneg h k)).trans a

private lemma form {t u x y : ℝ} (ht : prob t) (hu : prob u) (hx : prob x) (hy : prob y)
    (uy : u ≤ y) (ym : y ≤ max t x) : val t u x y = max (max t x+y) (twice t x y+u+agree t x*(y-u)) := by
  obtain ⟨p,q⟩ := posMass ht hx hy ym
  obtain ⟨h,k,_,_⟩ := data_pos ht hx
  have hsingle : max (t*x) ((1-t)*(1-x)) + max (t*(1-x)) ((1-t)*x) = max t x := prior ht hx
  rw [p] at hsingle
  unfold val twice br
  rw [prior hu hy,max_eq_right uy,p,q,max_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left uy (add_nonneg h k)) _)]
  rw [add_max,max_comm];congr 1
  · nlinarith only [hsingle]
  · unfold agree;ring

private lemma both {t u x y : ℝ} (ht : prob t) (hu : prob u) (hx : prob x) (hy : prob y) : max t x+max u y ≤ val t u x y := by
  have l := le_max_right (one (t*x) ((1-t)*(1-x)) y+agree t x*u) (max (t*x) ((1-t)*(1-x))+agree t x*one u (1-u) y)
  have r := le_max_right (one (t*(1-x)) ((1-t)*x) y+disagree t x*u) (max (t*(1-x)) ((1-t)*x)+disagree t x*one u (1-u) y)
  have hsingle : max (t*x) ((1-t)*(1-x)) + max (t*(1-x)) ((1-t)*x) = max t x := prior ht hx
  unfold val br; unfold agree at l; unfold disagree at r;rw [←prior hu hy];nlinarith only [l,r,hsingle]

private lemma lowForm {t u a b : ℝ} (ht : prob t) (hu : prob u) (ha : prob a) (hb : prob b) (ab : a≤b) (tb : t≤b) (ua : u≤a) :
    val t u b a = max (b+a) (t*b+a+disagree t b*u) := by
  obtain ⟨p,q⟩ := posMass ht hb ha (ab.trans (le_max_right ..))
  obtain ⟨h,k,H,K⟩ := data_pos ht hb
  have s : t*(1-b) ≤ (1-t)*b := by nlinarith
  unfold val br
  rw [prior hu ha,max_eq_right ua,p,q,max_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left ua (add_nonneg h k)) _)]
  rw [binary _ _ _ H K ha,max_eq_right s,max_add]
  have dom : (1-t)*b + (t*(1-b)+(1-t)*b)*u ≤ (1-t)*b + (t*(1-b)+(1-t)*b)*a := add_le_add_right (mul_le_mul_of_nonneg_left ua (add_nonneg H K)) _
  rw [max_right_comm, max_eq_right dom,add_max];congr 1 <;> try unfold disagree
  all_goals ring

private lemma swap {t u a b : ℝ} (ht : prob t) (hu : prob u) (ha : prob a) (hb : prob b) (ab : a≤b) (tb : t≤b) (ua : u≤a) :
    t*b+a+disagree t b*u ≤ val u t a b := by
  obtain ⟨h,k,H,K⟩ := data_pos hu ha
  have c := le_max_right (one (u*a) ((1-u)*(1-a)) b+agree u a*t) (max (u*a) ((1-u)*(1-a))+agree u a*one t (1-t) b)
  have d := le_max_left (one (u*(1-a)) ((1-u)*a) b+disagree u a*t) (max (u*(1-a)) ((1-u)*a)+disagree u a*one t (1-t) b)
  have v := le_max_left (u*a) ((1-u)*(1-a))
  have w : disagree u a*b ≤ one (u*(1-a)) ((1-u)*a) b := by rw [binary _ _ _ H K hb];exact le_max_right ..
  have g : 0 ≤ t*u+(1-t)*(1-u) := add_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [hu.1])) (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2))
  unfold val br;unfold agree disagree at *;rw [prior ht hb,max_eq_right tb] at *
  nlinarith only [c,d,v,w,mul_nonneg (sub_nonneg.mpr ab) g]

private lemma exchange {t u a b : ℝ} (ht : prob t) (hu : prob u) (ha : prob a) (hb : prob b) (ab : a≤b) :
    val t u b a ≤ max (val t u a b) (val u t a b) := by
  rcases le_total a u with h|h
  · rw [fixed ht hu hb ha h,twice_symm]; exact (keep ..).trans (le_max_left ..)
  rcases le_total t b with tb|bt
  · rw [lowForm ht hu ha hb ab tb h]
    apply le_trans _ (le_max_right ..);apply max_le
    · have v := both hu ht ha hb;simpa [max_eq_right h,max_eq_right tb,add_comm] using v
    · exact swap ht hu ha hb ab tb h
  · apply le_trans _ (le_max_left ..)
    rw [form ht hu hb ha h (by exact ab.trans (le_max_right ..)),form ht hu ha hb (h.trans ab) (bt.trans (le_max_left ..)),max_eq_left bt,max_eq_left (ab.trans bt),twice_symm t b a]
    apply max_le_max (by linarith)
    unfold agree
    have z : 0 ≤ 1-t+(2*t-1)*u := add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg (by linarith [ht.1]) (by linarith [hu.1]))
    nlinarith only [mul_nonneg (sub_nonneg.mpr ab) z]

theorem solution :
  ∀ (p q a b : ℝ), 1/2 ≤ p → p ≤ q → q ≤ 1 → 1/2 ≤ a → a ≤ b → b ≤ 1 →
    let one := fun (h k y : ℝ) => max (h*y) (k*(1-y)) + max (h*(1-y)) (k*y)
    let branch := fun (h k u y : ℝ) => max (one h k y + (h+k)*u) (max h k + (h+k)*one u (1-u) y)
    let value := fun (t u x y : ℝ) => branch (t*x) ((1-t)*(1-x)) u y + branch (t*(1-x)) ((1-t)*x) u y
    max (value p q b a) (value q p b a) ≤ max (value p q a b) (value q p a b) := by
  intro p q a b hp pq hq ha ab hb
  have P : prob p := ⟨hp,pq.trans hq⟩
  have Q : prob q := ⟨hp.trans pq,hq⟩
  have A : prob a := ⟨ha,ab.trans hb⟩
  have B : prob b := ⟨ha.trans ab,hb⟩
  change max (val p q b a) (val q p b a) ≤ max (val p q a b) (val q p a b)
  exact max_le (exchange P Q A B ab) (by simpa [max_comm] using exchange Q P A B ab)
