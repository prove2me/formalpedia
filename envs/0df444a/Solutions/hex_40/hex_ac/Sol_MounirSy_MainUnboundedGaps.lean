-- Prove2me | solution 1 for MounirSy.MainUnboundedGaps
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:00.914328+00:00
-- url     : https://prove2.me/submissions/e05a6efa-a7ab-4407-ad08-cb491ef0f53a

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/002-critical-gaps/CriticalGaps.lean
import Definitions.hex_82.hex_e5.Def_MounirSy_UnboundedGaps

/-!
# A bounded-gap obstruction for the 392 problem

Mounir Sy. Developed with AI assistance.
Lean 4.33.0, Mathlib v4.33.0. See the final theorem `unbounded_gaps`.
The indices are those of Meyerowitz and Selfridge, beginning at zero.
-/

namespace CriticalGaps
set_option maxHeartbeats 1200000









private theorem pell_facts (n : ℕ) :
    0 < (pell n).1 ∧ (n : ℤ) < (pell n).2 ∧ (pell n).2 % 2 = 1 ∧
    (pell n).1^2 + 1 = 2*(pell n).2^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hp, hq, ho, he⟩ := ih
    rw [pell]
    dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    linear_combination he

theorem critical_parameter (n : ℕ) : (pell n).2 = 2 * s n + 1 := by
  have h := (pell_facts n).2.2.1
  unfold s
  omega

/-- Integer constraints used in the central estimate. Here F = X*a + 2*Y*b,
T = u^2 + 2*v^2, B = 2*m*g^2 - F and a+b√2 = (X+Y√2)(u-v√2)^2. -/
private structure Bounds (X Y m g T a b F B : ℤ) : Prop where
  large : 200 ≤ Y
  xpos : 0 < X
  pellEq : X^2 + 1 = 2*Y^2
  gp : 0 < g
  mp : 3 ≤ m
  tp : g < T
  bp : 0 < b
  normEq : a^2 + g^2 = 2*b^2
  traceT : T = 2*Y*b - X*a
  traceF : F = X*a + 2*Y*b
  prod : T*F = X^2*g^2 + 2*b^2
  aux : T*a ≤ X*g^2
  err : B = 2*m*g^2 - F
  nz : B ≠ 0
  lo : (Y-1)^2 < m*(T-g)
  hi : m*(T+g) < (Y+1)^2

namespace Bounds
variable {X Y m g T a b F B : ℤ} (h : Bounds X Y m g T a b F B)
include h

private theorem scales :
    7*Y ≤ 5*X ∧ 2*X < 3*Y ∧ Y*g < 2*T ∧ 2*T < Y^2 := by
  have hy := h.large
  have hx := h.xpos
  have hg := h.gp
  have ht := h.tp
  have h1 : 7*Y ≤ 5*X := by
    by_contra! e
    nlinarith only [h.pellEq, mul_pos (show 0 < 7*Y + 5*X by omega)
      (sub_pos.mpr e), mul_nonneg (show 0 ≤ Y-200 by omega) (show 0 ≤ Y+200 by omega)]
  have h2 : 2*X < 3*Y := by
    by_contra! e
    nlinarith only [h.pellEq, mul_nonneg (show 0 ≤ 2*X + 3*Y by omega)
      (sub_nonneg.mpr e), sq_nonneg Y]
  have h3 : Y*g < 2*T := by
    have k := mul_lt_mul_of_pos_right h.lo (show 0 < T+g by omega)
    have l := mul_lt_mul_of_pos_right h.hi (show 0 < T-g by omega)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ Y by omega)
    linarith only [k,l,hg]
  refine ⟨h1, h2, h3, ?_⟩
  nlinarith only [h.hi, mul_nonneg (sub_nonneg.mpr h.mp) (show 0 ≤ T+g by omega),
    mul_nonneg (show 0 ≤ Y-200 by omega) (show 0 ≤ Y+196 by omega), hg]

private theorem b_bound : 8*b^2 ≤ T + 40*g^2 := by
  have ⟨_, hx, ht, hty⟩ := h.scales
  have hg := h.gp
  have hT := h.tp
  have hb := h.bp
  have hy := h.large
  by_cases ha : 0 ≤ a
  · have hsmall : a < 3*g := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ T by omega)
      linarith only [h.aux, mul_lt_mul_of_pos_right hx (sq_pos_of_pos hg),
        mul_lt_mul_of_pos_right ht hg]
    nlinarith only [h.normEq, mul_nonneg (show 0 ≤ 3*g+a by omega)
      (show 0 ≤ 3*g-a by omega), hT, hg]
  · have hem : 2*Y*b ≤ T := by
      linarith only [h.traceT, mul_nonpos_of_nonneg_of_nonpos h.xpos.le (by omega : a ≤ 0)]
    have k := mul_le_mul_of_nonneg_right hem (show 0 ≤ 2*Y*b by positivity)
    have l := mul_le_mul_of_nonneg_right hem (show 0 ≤ T by omega)
    have w : 8*b^2 ≤ T := by
      apply le_of_mul_le_mul_left _ (show 0 < Y^2 by positivity)
      linarith only [k,l, mul_lt_mul_of_pos_right hty (show 0 < T by omega)]
    linarith only [w, sq_nonneg g]

/-- An integer version of the two endpoint estimates. -/
private theorem endpoints :
    (4*|B|-1)*T + 8*m*g^3 < (16*Y+52)*g^2 := by
  have eq : B*T = (2*m*T-2*Y^2+1)*g^2 - 2*b^2 := by
    rw [h.err]
    linear_combination -h.prod - g^2 * h.pellEq
  have gl := mul_lt_mul_of_pos_right h.lo (sq_pos_of_pos h.gp)
  have gu := mul_lt_mul_of_pos_right h.hi (sq_pos_of_pos h.gp)
  rcases le_total 0 B with e | e
  · rw [abs_of_nonneg e]
    linarith only [eq, gu, sq_nonneg b, sq_nonneg g, h.tp, h.gp]
  · rw [abs_of_nonpos e]
    linarith only [eq, gl, h.b_bound, sq_nonneg g]

private theorem sizes :
    |B| < 3*g ∧ |B| * T < 6*Y*g^2 ∧ T < 6*Y*g^2 := by
  have hg := h.gp
  have hy := h.large
  have hm := h.mp
  have ht : 0 < T := lt_trans hg h.tp
  have hn : 1 ≤ |B| := by have := abs_pos.mpr h.nz; omega
  have k : (4*|B|-1)*T + 8*m*g^3 < 17*Y*g^2 := by
    linarith only [h.endpoints, mul_nonneg (show 0 ≤ Y-52 by omega) (sq_nonneg g)]
  have e := mul_le_mul_of_nonneg_right hn ht.le
  have q : 0 ≤ m*g^3 := by positivity
  refine ⟨?_, by linarith only [k,e,q,show 0 ≤ Y*g^2 by positivity], by linarith only [k,e,q,show 0 ≤ Y*g^2 by positivity]⟩
  by_contra! he
  have u : 7*Y^2 < 8*m*T := by
    nlinarith only [h.lo, mul_nonneg (show 0 ≤ Y-16 by omega) (show 0 ≤ Y by omega),
      (show 0 ≤ m*g by positivity)]
  have w : 11*g*T + 8*m*g^3 < 17*Y*g^2 := by
    linarith only [k, mul_nonneg (show 0 ≤ 4*|B|-1-11*g by omega) ht.le]
  have v : 0 ≤ g*((22*T-17*Y*g)^2 + 19*(Y*g)^2) := by positivity
  linarith only [v, mul_lt_mul_of_pos_right u (show 0 < g^3 by positivity),
    mul_lt_mul_of_pos_right w ht]

/-- The equality case b = g hits an endpoint. -/
private theorem unequal : b ≠ g := by
  intro e
  have hg := h.gp
  have ht := h.tp
  have ha : a = g ∨ a = -g := by
    have : (a-g)*(a+g) = 0 := by nlinarith only [h.normEq, congrArg (· ^ 2) e]
    rcases mul_eq_zero.mp this with w|w <;> omega
  have dvd : g ∣ B := by
    rw [h.err,h.traceF,e]
    rcases ha with w|w
    · exact ⟨2*m*g-X-2*Y, by rw [w]; ring⟩
    · exact ⟨2*m*g+X-2*Y, by rw [w]; ring⟩
  have he : T*F = (2*Y^2+1)*g^2 := by
    rw [h.prod,e]
    linear_combination g^2 * h.pellEq
  have hf : T+F = 4*Y*g := by rw [h.traceF,h.traceT,e]; ring
  have eq : B*T = (2*m*T-2*Y^2-1)*g^2 := by
    rw [h.err]
    linear_combination -he
  rcases lt_or_gt_of_ne h.nz with hn|hp
  · have k := Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr dvd)
    linarith only [eq, mul_lt_mul_of_pos_right h.lo (sq_pos_of_pos hg),
      mul_le_mul_of_nonneg_right k (show 0 ≤ T-g by omega),
      congrArg (· * g) hf, congrArg (· * g) h.err]
  · have k := Int.le_of_dvd hp dvd
    linarith only [eq, mul_lt_mul_of_pos_right h.hi (sq_pos_of_pos hg),
      mul_le_mul_of_nonneg_right k (show 0 ≤ T+g by omega),
      congrArg (· * g) hf, congrArg (· * g) h.err]

private theorem positive_side (ha : 0 ≤ a) :
    3*g < 7*a + 10*b ∧ 7*a + 10*b < 21*g := by
  have hg := h.gp
  have hy := h.large
  have hb := h.bp
  have ht : 0 < T := lt_trans hg h.tp
  have ⟨hx,_,hs,_⟩ := h.scales
  have e : g < 2*b := by
    by_contra! k
    nlinarith only [h.normEq, sq_nonneg a, sq_pos_of_pos hb,
      mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ g+2*b by omega)]
  refine ⟨by omega, ?_⟩
  have upper : 2*b^2 < 10*g^2 := by
    have ka : a < 3*g := by
      apply lt_of_mul_lt_mul_left _ ht.le
      linarith only [h.aux,mul_lt_mul_of_pos_right h.scales.2.1 (sq_pos_of_pos hg),
        mul_lt_mul_of_pos_right hs hg]
    nlinarith only [h.normEq, mul_pos (show 0 < 3*g+a by omega)
      (show 0 < 3*g-a by omega), sq_pos_of_pos hg]
  have c : Y*(7*a+10*b) ≤ 5*F := by
    linarith only [h.traceF, mul_le_mul_of_nonneg_right hx ha]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T*Y by positivity)
  have d : 100 ≤ Y^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right c ht.le, h.prod, upper,
    show X^2*g^2 + g^2 = 2*Y^2*g^2 by linear_combination g^2 * h.pellEq,
    mul_lt_mul_of_pos_right hs (show 0 < Y*g by positivity),
    mul_le_mul_of_nonneg_right d (sq_nonneg g), sq_nonneg g]

private theorem negative_side (ha : a < 0) (hg : 7 ≤ g) :
    0 < 7*a+10*b+B ∧ 7*a+10*b+B < 2*g^2 := by
  have hy := h.large
  have hb := h.bp
  have ht : 0 < T := lt_trans h.gp h.tp
  have ⟨k, l, r⟩ := h.sizes
  have hB := le_abs_self B
  have he : (10*b-7*a)*(7*a+10*b) = 2*b^2+49*g^2 := by
    linear_combination -49*h.normEq
  have hp : 0 < 7*a+10*b := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 10*b-7*a by omega)
    rw [he]
    positivity
  have q : Y*(10*b-7*a) ≤ 5*T := by
    linarith only [h.traceT, mul_le_mul_of_nonpos_right h.scales.1 ha.le]
  constructor
  · apply pos_of_mul_pos_left _ ht.le
    linarith only [mul_le_mul_of_nonneg_right q hp.le,
      congrArg (Y * ·) he, mul_le_mul_of_nonneg_right (neg_le_abs B) ht.le,
      l, show 0 ≤ Y*b^2 by positivity, show 0 ≤ Y*g^2 by positivity]
  by_cases w : b ≤ g
  · nlinarith only [ha,w,show B < 3*g by omega,
      mul_nonneg (show 0 ≤ g-7 by omega) (show 0 ≤ g by omega),hg]
  have d : b < 3*g^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*Y by omega)
    linarith only [r,h.traceT,mul_neg_of_pos_of_neg h.xpos ha]
  have z : 5*(7*a+10*b) ≤ b+25*g := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*b by omega)
    linarith only [he, mul_nonpos_of_nonpos_of_nonneg ha.le hp.le,
      mul_nonneg (show 0 ≤ b-g by omega) (show 0 ≤ g by omega), sq_nonneg g]
  nlinarith only [z,d,show B < 3*g by omega,
    mul_nonneg (show 0 ≤ g-7 by omega) (show 0 ≤ g by omega),hg]
omit h in
private theorem no_sq (x k : ℤ) (hk : 0 ≤ k) (l : k^2 < x^2) (r : x^2 < (k+1)^2) : False := by
  by_cases e : -k ≤ x ∧ x ≤ k
  · nlinarith only [l,mul_nonneg (by omega : 0 ≤ k+x) (by omega : 0 ≤ k-x)]
  have : x ≤ -k-1 ∨ k+1 ≤ x := by omega
  rcases this with p|p
  · nlinarith only [r,mul_nonneg (by omega : 0 ≤ -x-k-1) (by omega : 0 ≤ -x+k+1)]
  · nlinarith only [r,mul_nonneg (by omega : 0 ≤ x-k-1) (by omega : 0 ≤ x+k+1)]


omit h in
private theorem between (x k : ℤ) : 0 ≤ (x-k)*(x-k-1) := by
  by_cases e : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem small_positive (ha : 0 ≤ a) (hc : g = 1 ∨ g = 7 ∨ g = 9) :
    g = 7 ∧ a = 1 ∧ b = 5 := by
  have hg := h.gp
  have hb := h.bp
  have hd := h.unequal
  have lim := (h.positive_side ha).2
  have en := h.normEq
  have l : 7*g < 10*b := by
    by_contra! w
    nlinarith only [mul_nonneg (show 0 ≤ 7*g-10*b by omega) (show 0 ≤ 7*g+10*b by omega),
      sq_pos_of_pos hg, sq_nonneg a, en]
  have r : 4*b < 5*g := by
    by_contra! w
    have c : 5*a < 7*g := by omega
    nlinarith only [en, sq_pos_of_pos hg,
      mul_nonneg (show 0 ≤ 4*b-5*g by omega) (show 0 ≤ 4*b+5*g by omega),
      mul_nonneg (show 0 ≤ 7*g-5*a by omega) (show 0 ≤ 7*g+5*a by omega)]
  rcases hc with e|e|e
  · omega
  · have : b = 5 ∨ b = 6 ∨ b = 8 := by omega
    subst g
    rcases this with e|e|e <;> subst b
    · have : a = 1 := by nlinarith only [en,ha,between a 1, show 0 ≤ a*a by positivity]
      exact ⟨rfl,this,rfl⟩
    · exfalso; apply no_sq a 4 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 8 <;> norm_num <;> linarith only [en]
  · have : b = 7 ∨ b = 8 ∨ b = 10 ∨ b = 11 := by omega
    subst g
    rcases this with e|e|e|e <;> subst b
    · exfalso; apply no_sq a 4 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 6 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 10 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 12 <;> norm_num <;> linarith only [en]

private theorem obstruction (hc : g = 1 ∨ g = 7 ∨ g = 9 ∨ 12 ≤ g) :
    0 < 7*a+10*b+B ∧ 7*a+10*b+B < 2*g^2 := by
  have k := h.sizes.1; have hB := le_abs_self B; have hN := neg_le_abs B
  rcases le_or_gt 0 a with ha|ha
  · have ⟨p,q⟩ := h.positive_side ha
    by_cases w : 12 ≤ g
    · exact ⟨by omega, by nlinarith only [q, show B < 3*g by omega, mul_nonneg (by omega : 0 ≤ g-12) h.gp.le]⟩
    have ⟨e,u,v⟩ := h.small_positive ha (by omega)
    subst g a b
    constructor <;> norm_num <;> omega
  · by_cases w : 7 ≤ g
    · exact h.negative_side ha w
    have e : g = 1 := by omega
    have t := h.sizes.2.2
    have hy := h.large
    have l : 2*Y*b < T := by
      linarith only [h.traceT, mul_neg_of_pos_of_neg h.xpos ha]
    have c : b < 3 := by
      apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ 2*Y)
      rw [e] at t
      linarith only [t,l]
    have hb := h.bp
    have hd := h.unequal
    have f : b = 2 := by omega
    have en := h.normEq
    rw [e,f] at en
    exfalso; apply no_sq a 2 <;> norm_num <;> linarith only [en]

end Bounds

/-- The Pell update is invertible over every residue ring. -/
private def Same (d : ℤ) (i j : ℕ) : Prop :=
  (pell i).1 ≡ (pell j).1 [ZMOD d] ∧ (pell i).2 ≡ (pell j).2 [ZMOD d]

private theorem step_same {d : ℤ} {i j : ℕ} (h : Same d i j) :
    Same d (i+1) (j+1) :=
  ⟨(h.1.mul_left 3).add (h.2.mul_left 4), (h.1.mul_left 2).add (h.2.mul_left 3)⟩

private theorem undo_same {d : ℤ} {i j : ℕ} (h : Same d (i+1) (j+1)) :
    Same d i j := by
  have a := (h.1.mul_left 3).sub (h.2.mul_left 4)
  have b := (h.2.mul_left 3).sub (h.1.mul_left 2)
  rw [pell, pell] at a b
  dsimp only at a b
  ring_nf at a b
  exact ⟨a,b⟩

private theorem returns (D : ℕ) (hd : 0 < D) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ, Same (D : ℤ) (1+P*t) 1 := by
  let reduce (x : ℤ) : Fin D := ⟨(x % (D : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (by omega : 0 < (D : ℤ))
    omega⟩
  let f (n : ℕ) := (reduce (pell n).1, reduce (pell n).2)
  have collide : ∃ i j, i < j ∧ f i = f j := by
    by_contra! hu
    have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (hu i j l e).elim
      · exact l
      · exact (hu j i l e.symm).elim
    have fin := Finite.of_injective f inj
    exact fin.not_infinite (inferInstance : Infinite ℕ)
  obtain ⟨i,j,ij,eq⟩ := collide
  have rem {x y : ℤ} (e : reduce x = reduce y) : x ≡ y [ZMOD (D : ℤ)] := by
    have k := congrArg Fin.val e
    dsimp [reduce] at k
    have a := Int.emod_nonneg x (show (D : ℤ) ≠ 0 by omega)
    have b := Int.emod_nonneg y (show (D : ℤ) ≠ 0 by omega)
    change x % (D : ℤ) = y % (D : ℤ)
    omega
  have back : ∀ (l P : ℕ), Same (D : ℤ) (P+l) l → Same (D : ℤ) P 0 := by
    intro l
    induction l with
    | zero => exact fun P e => e
    | succ l ih => exact fun P e => ih P (undo_same e)
  let P := j-i
  have first : Same (D : ℤ) P 0 := by
    apply back i
    rw [show P+i=j by unfold P; omega]
    exact ⟨rem (congrArg Prod.fst eq.symm), rem (congrArg Prod.snd eq.symm)⟩
  have shift (n : ℕ) : Same (D : ℤ) (P+n) n := by
    induction n with
    | zero => exact first
    | succ n ih => exact step_same ih
  refine ⟨P,by unfold P; omega,?_⟩
  intro t
  induction t with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
  | succ t ih =>
    rw [show 1+P*(t+1)=P+(1+P*t) by ring]
    exact ⟨(shift _).1.trans ih.1, (shift _).2.trans ih.2⟩

private theorem odd_gap {u : ℤ} (v : ℤ) (ho : u % 2 = 1) :
    u^2 % 8 = 1 ∧ (gap u v = 1 ∨ gap u v = 7 ∨ gap u v = 9 ∨ 12 ≤ gap u v) := by
  have e : u^2 % 8 = 1 := by
    rw [pow_two,Int.mul_emod]
    have : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  have f : v^2 % 4 = 0 ∨ v^2 % 4 = 1 := by
    rw [pow_two, Int.mul_emod]
    have : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  refine ⟨e,?_⟩
  unfold gap
  rcases le_total 0 (u^2-2*v^2) with l|l
  · rw [abs_of_nonneg l]; omega
  · rw [abs_of_nonpos l]; omega

private theorem multiplier {n m u v : ℤ} (hn : 0 ≤ n) (w : Witness n m u v) : 3 ≤ m := by
  obtain ⟨mp, up, vp, l, r, p, q⟩ := w
  have h (z : ℤ) (hz : 0 < z) (a : n^2 < z^2) (b : z^2 < (n+1)^2) : False := by
    by_cases h : z ≤ n
    · nlinarith only [a,mul_nonneg (show 0 ≤ n-z by omega) (show 0 ≤ n+z by omega)]
    · nlinarith only [b,mul_nonneg (show 0 ≤ z-n-1 by omega) (show 0 ≤ z+n+1 by omega)]
  by_contra! he
  have : m = 1 ∨ m = 2 := by omega
  rcases this with e|e <;> subst m
  · exact h v vp (by linarith) (by linarith)
  · exact h u up (by linarith) (by linarith)

private theorem make_bounds {X Y n m u v : ℤ}
    (hn : Y = 2*n+1) (hy : 200 ≤ Y) (hx : 0 < X) (pellEq : X^2 + 1 = 2*Y^2)
    (ho : u % 2 = 1) (w : Witness n m u v) :
    ∃ T a b F B, Bounds X Y m (gap u v) T a b F B := by
  let T := u^2+2*v^2
  let g := gap u v
  let a := X*T-4*Y*u*v
  let b := Y*T-2*X*u*v
  let F := X*a+2*Y*b
  have hmult := multiplier (by omega) w
  obtain ⟨hm,hu,hv,l,r,p,q⟩ := w
  have ⟨eu,hg⟩ := odd_gap v ho
  have gp : 0 < g := by unfold g; omega
  have g2 : g^2 = T^2 - 8*u^2*v^2 := by
    unfold g gap T
    rw [sq_abs]
    ring
  have tu : 0 < T := by unfold T; positivity
  have t : g < T ∧ (Y-1)^2 < m*(T-g) ∧ m*(T+g) < (Y+1)^2 := by
    unfold g gap T
    rw [hn]
    rcases le_total 0 (u^2-2*v^2) with e|e
    · rw [abs_of_nonneg e]
      exact ⟨by nlinarith only [sq_pos_of_pos hv],by linarith only [p],by linarith only [r]⟩
    · rw [abs_of_nonpos e]
      exact ⟨by nlinarith only [sq_pos_of_pos hu],by linarith only [l],by linarith only [q]⟩
  have bp : 0 < b := by
    apply pos_of_mul_pos_left _ (show 0 ≤ Y*T+2*X*u*v by positivity)
    have eq : b*(Y*T+2*X*u*v) = Y^2*g^2 + 4*u^2*v^2 := by
      unfold b
      linear_combination -Y^2 * g2 - 4*u^2*v^2 * pellEq
    rw [eq]
    positivity
  have ne : a^2+g^2 = 2*b^2 := by
    unfold a b
    linear_combination g2 + (T^2-8*u^2*v^2) * pellEq
  refine ⟨T,a,b,F,2*m*g^2-F, hy,hx,pellEq,gp,hmult,t.1,bp,ne,?_,rfl,?_,?_,rfl,?_,t.2.1,t.2.2⟩
  · unfold a b
    linear_combination T * pellEq
  · unfold F a b
    linear_combination -X^2 * g2
  · have eq : T*a = X*g^2 - 4*u*v*b := by
      unfold a b
      linear_combination -X * g2
    linarith only [eq, show 0 ≤ 4*u*v*b by positivity]
  · have e : F = 2*(Y^2*T - 2*X*Y*u*v + Y*b) - T := by
      unfold F a
      linear_combination T * pellEq
    rw [e,show 2*m*g^2 = 2*(m*g^2) by ring]
    unfold T
    omega

/-- The congruence criterion excluding odd first coordinates. -/
private theorem exclude_odd {X Y n m u v : ℤ}
    (hn : Y = 2*n+1) (hy : 200 ≤ Y) (hx : 0 < X) (pellEq : X^2 + 1 = 2*Y^2)
    (ho : u % 2 = 1) (w : Witness n m u v)
    (cx : X ≡ 7 [ZMOD 2*(gap u v)^2]) (cy : Y ≡ 5 [ZMOD 2*(gap u v)^2]) : False := by
  obtain ⟨T,a,b,F,B,h⟩ := make_bounds hn hy hx pellEq ho w
  have ⟨p,q⟩ := h.obstruction (odd_gap v ho).2
  have d : 2*(gap u v)^2 ∣ 7*a+10*b+B := by
    have z := ((cx.mul_right a).add (cy.mul_right (2*b))).dvd
    obtain ⟨k,hk⟩ := z
    refine ⟨k+m,?_⟩
    rw [h.err,h.traceF]
    linear_combination hk
  exact (not_lt_of_ge (Int.le_of_dvd p d)) q

/-- Removing a factor of two interchanges the roles of the two squares. -/
private theorem exclude_all {X Y n : ℤ}
    (hn : Y = 2*n+1) (hy : 200 ≤ Y) (hx : 0 < X) (pellEq : X^2 + 1 = 2*Y^2)
    (G : ℤ) (cong : ∀ g : ℤ, 0 < g → g ≤ G →
      X ≡ 7 [ZMOD 2*g^2] ∧ Y ≡ 5 [ZMOD 2*g^2])
    (m u v : ℤ) (w : Witness n m u v) (lim : gap u v ≤ G) : False := by
  suffices f : ∀ k : ℕ, ∀ M U V : ℤ, U+V ≤ k → Witness n M U V → gap U V ≤ G → False by
    exact f (u+v).toNat m u v (by omega) w lim
  intro k
  induction k with
  | zero =>
    intro M U V h hw _
    have := hw.2.1
    have := hw.2.2.1
    omega
  | succ k ih =>
    intro M U V h hw bound
    by_cases ho : U % 2 = 1
    · have hg := (odd_gap V ho).2
      have e := cong (gap U V) (by omega) bound
      exact exclude_odd hn hy hx pellEq ho hw e.1 e.2
    have he : U = 2*(U/2) := by omega
    obtain ⟨hm,hu,hv,l,r,p,q⟩ := hw
    let z := U/2
    have hz : U = 2*z := he
    apply ih (2*M) V z (by omega)
    · rw [hz] at l r
      exact ⟨by omega,hv,by omega,by linarith only [p],by linarith only [q],
        by linarith only [l],by linarith only [r]⟩
    · have eq : gap U V = 2*gap V z := by
        unfold gap
        rw [hz,show (2*z)^2-2*V^2 = -(2*(V^2-2*z^2)) by ring, abs_neg, abs_mul,
          abs_of_pos (show (0 : ℤ) < 2 by decide)]
      have g0 : 0 ≤ gap V z := abs_nonneg _
      omega

/-- For each bound there is an infinite arithmetic progression of critical
indices, all past the exceptional cases, on which every witness exceeds it. -/
theorem unbounded_gaps (G : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ,
      let N := 1 + P * (200+t)
      14 < s N ∧ ∀ m u v : ℤ, Witness (s N) m u v → (G : ℤ) < gap u v := by
  let D := 2 * G.factorial^2
  have pos : 0 < D := by unfold D; have := G.factorial_pos; positivity
  obtain ⟨P,hp,pr⟩ := returns D pos
  refine ⟨P,hp,?_⟩
  intro t
  let N := 1 + P * (200+t)
  change 14 < s N ∧ ∀ m u v : ℤ, Witness (s N) m u v → (G : ℤ) < gap u v
  obtain ⟨hx,hy,_,he⟩ := pell_facts N
  have hn : 200 ≤ N := by unfold N; nlinarith
  have large : 200 ≤ (pell N).2 := by omega
  have hn' := critical_parameter N
  refine ⟨by omega,?_⟩
  intro m u v hw
  by_contra! l
  refine exclude_all hn' large hx he G ?_ m u v hw l
  intro g hg gl
  have gd : g ∣ (G.factorial : ℤ) := by
    have d := Nat.dvd_factorial (show 0 < g.toNat by omega) (show g.toNat ≤ G by omega)
    have e := Int.natCast_dvd_natCast.mpr d
    rwa [Int.toNat_of_nonneg hg.le] at e
  have d : 2*g^2 ∣ (D : ℤ) := by
    unfold D
    push_cast
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd gd 2)
  have cs : Same (D : ℤ) N 1 := pr (200+t)
  exact ⟨cs.1.of_dvd d, cs.2.of_dvd d⟩

/-- The forward orbit of a starter under multiplication by 1 + √2. -/
def orbit (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z
  | k+1 => ((orbit z k).1 + 2*(orbit z k).2, (orbit z k).1 + (orbit z k).2)

theorem orbit_gap (z : ℤ × ℤ) (k : ℕ) :
    gap (orbit z k).1 (orbit z k).2 = gap z.1 z.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, orbit]
    simp only [gap]
    rw [show ((orbit z k).1 + 2*(orbit z k).2)^2 -
        2*((orbit z k).1 + (orbit z k).2)^2 =
        -((orbit z k).1^2 - 2*(orbit z k).2^2) by ring, abs_neg]

private theorem bounded (L : List (ℤ × ℤ)) :
    ∃ G : ℕ, ∀ z ∈ L, gap z.1 z.2 ≤ (G : ℤ) := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons z l ih =>
    obtain ⟨G,hG⟩ := ih
    refine ⟨G+(gap z.1 z.2).toNat, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with e|e
    · subst w; omega
    · have := hG w e; omega

/-- Even allowing arbitrary multipliers and orbit depths, finitely many
starters miss all indices in a common infinite arithmetic progression. -/
theorem finite_starters (L : List (ℤ × ℤ)) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ, 14 < s (1+P*(200+t)) ∧
      ∀ z ∈ L, ∀ (k : ℕ) (m : ℤ),
        ¬Witness (s (1+P*(200+t))) m (orbit z k).1 (orbit z k).2 := by
  obtain ⟨G,limit⟩ := bounded L
  obtain ⟨P,hP,progression⟩ := unbounded_gaps G
  refine ⟨P,hP,fun t => ⟨(progression t).1,?_⟩⟩
  intro z hz k m hw
  have e := (progression t).2 m _ _ hw
  rw [orbit_gap] at e
  exact (not_lt_of_ge (limit z hz)) e


end CriticalGaps

open CriticalGaps

theorem solution (G : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ,
      let N := 1 + P * (200+t)
      14 < s N ∧ ∀ m u v : ℤ, Witness (s N) m u v → (G : ℤ) < gap u v := CriticalGaps.unbounded_gaps G
