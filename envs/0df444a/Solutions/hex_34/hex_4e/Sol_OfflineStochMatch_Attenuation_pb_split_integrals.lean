-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.pb_split_integrals
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:11:02.152778+00:00
-- url     : https://prove2.me/submissions/10bff193-11ad-4be2-bbe9-0b584429c7f4

import Mathlib

noncomputable section
namespace Gram
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

def E : List ℝ → (ℕ → ℝ → ℝ) → ℝ
  | [], h => h 0 0
  | p :: l, h => p * E l (fun n u => h (n+1) u) + (1-p) * E l (fun n u => h n (u+p))

def Ok (b : ℝ) (l : List ℝ) := ∀ p ∈ l, 0 ≤ p ∧ p ≤ b
variable {b : ℝ} {l : List ℝ}

lemma E_add (l : List ℝ) (h g : ℕ → ℝ → ℝ) :
    E l (fun n u => h n u + g n u) = E l h + E l g := by
  induction l generalizing h g with
  | nil => rfl
  | cons p l ih => simp only [E]; rw [ih, ih]; ring

lemma E_le (hb : b ≤ 1) (hl : Ok b l) (h g : ℕ → ℝ → ℝ)
    (hg : ∀ n u, 0 ≤ u → u ≤ l.sum → h n u ≤ g n u) : E l h ≤ E l g := by
  induction l generalizing h g with
  | nil => exact hg 0 0 le_rfl le_rfl
  | cons p l ih =>
    obtain ⟨hp, hp'⟩ := hl p (by simp)
    specialize ih (fun q hq => hl q (by simp [hq]))
    rw [E, E]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun n u hu hu' =>
      hg _ _ hu (by rw [List.sum_cons]; linarith)) hp)
      (mul_le_mul_of_nonneg_left (ih _ _ fun n u hu hu' =>
        hg _ _ (by linarith) (by rw [List.sum_cons]; linarith)) (by linarith))

lemma E_mul (l : List ℝ) (c : ℝ) (h : ℕ → ℝ → ℝ) :
    E l (fun n u => c * h n u) = c * E l h := by
  induction l generalizing h with
  | nil => rfl
  | cons p l ih => simp only [E]; rw [ih, ih]; ring

lemma charge (_hb : 0 < b) (hb' : b ≤ 1) (hl : Ok b l)
    (a : ℝ) (ha : b ≤ a) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) :
    E l (fun n u => ((n:ℝ)-l.sum+u) * h n / (a+u)) ≤
      E l (fun n u => u * h (n+1) / (a-b+u)) := by
  induction l generalizing a h with
  | nil => simp [E]
  | cons p l ih =>
    obtain ⟨hp,hp'⟩ := hl p (by simp)
    have hl' : Ok b l := fun q hq => hl q (by simp [hq])
    have hi := ih hl' a ha (fun n => h (n+1)) (fun n => hh (n+1))
    have hi' := ih hl' (a+p) (by linarith) h hh
    have he := E_le hb' hl' (fun n u => p*h (n+1)/(a+u))
      (fun n u => p*h (n+1)/(a+p-b+u)) fun n u hu hu' => by
      by_cases h0 : p = 0
      · simp [h0]
      exact div_le_div_of_nonneg_left (by exact mul_nonneg hp (hh _)) (by
        have : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
        linarith) (by linarith)
    rw [E,E,List.sum_cons]
    rw [show (fun (n : ℕ) u => ((↑(n+1) : ℝ)-(p+l.sum)+u) * h (n+1) / (a+u)) =
      fun (n : ℕ) (u : ℝ) => ((n:ℝ)-l.sum+u)*h (n+1)/(a+u) + (1-p)*(h (n+1)/(a+u)) by
        funext n u; push_cast; ring, E_add, E_mul]
    rw [show (fun (n : ℕ) u => ((n:ℝ)-(p+l.sum)+(u+p))*h n/(a+(u+p))) =
      fun (n : ℕ) (u : ℝ) => ((n:ℝ)-l.sum+u)*h n/(a+p+u) by funext; ring]
    rw [show (fun (n : ℕ) u => (u+p)*h (n+1)/(a-b+(u+p))) =
      fun (n : ℕ) (u : ℝ) => u*h (n+1)/(a+p-b+u) + p*(h (n+1)/(a+p-b+u)) by funext; ring,E_add]
    simp only [mul_div_assoc] at he
    rw [E_mul] at he
    have hp1 : 0 ≤ 1-p := by linarith
    linarith only [mul_le_mul_of_nonneg_left hi hp, mul_le_mul_of_nonneg_left hi' hp1,
      mul_le_mul_of_nonneg_left he hp1]

def w (k j : ℝ) := (k+1) / ((j+1)*(j+2))
def R (k z f j : ℝ) :=
  (k+2)/6*z^2 + (1 - 2*(k+2)/(j+3))*z*f - 2/(j+3)*f^2
def A (k z f : ℝ) := z^2/6 + f^2/(k+2)
def d (k : ℝ) := (k-2)/(2*(k+2))
def c (k : ℝ) := (7*k+4)/(9*(k+2))
def H (k z f j : ℝ) :=
  if j < k then if j+1 = k then A k z f else z^2/6
  else w k j * ((k+2)*(1/2 - (k+3)/(3*(j+3)))*z^2 +
    (1 - 2*(k+2)/(j+3))*z*f - 2/(j+3)*f^2)

lemma quad (a r t z f : ℝ) (ha : 0 < a) (h : r^2 ≤ 4*a*t) :
    0 ≤ a*z^2 + r*z*f + t*f^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
  nlinarith only [sq_nonneg (2*a*z+r*f), mul_le_mul_of_nonneg_right h (sq_nonneg f)]

lemma first (k z f : ℝ) (hk : 2 ≤ k) :
    (k+1/2)/(k+3)*d k*f^2 ≤ R k z f k + A k z f / 2 * (k+2) := by
  have hk0 : 0 < k := by linarith
  have h := quad ((k+2)/4) (1 - 2*(k+2)/(k+3))
    (1/2 - 2/(k+3) - (k+1/2)/(k+3)*d k) z f (by positivity) (by
      unfold d
      field_simp
      ring_nf
      nlinarith)
  unfold R A
  field_simp at h ⊢
  linarith only [h]
lemma second (k z f : ℝ) (hk : 2 ≤ k) :
    (k+1/2)/(k+1+3)*c k*f^2 ≤ R k z f (k+1) + d k*f^2 +
      3/8 * (k+3)/(k+1)*f^2 := by
  have hk0 : 0 < k := by linarith
  have h := quad ((k+2)/6) (1 - 2*(k+2)/(k+1+3))
    (-2/(k+1+3) + d k + 3/8*(k+3)/(k+1) - (k+1/2)/(k+1+3)*c k) z f
    (by positivity) (by
      unfold c d
      field_simp
      ring_nf
      nlinarith)
  unfold R
  rw [neg_div] at h
  linarith only [h]
lemma later (k z f j : ℝ) (hk : 2 ≤ k) (hj : k+2 ≤ j) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    (k+1/2)/(j+3)*c k*f^2 ≤ R k z f j + c k*f^2 := by
  have hk0 : 0 < k := by linarith
  have hj0 : 0 < j := by linarith
  have h := quad ((k+2)/6) (-(k-1)/(j+3))
    (-2/(j+3) + c k - (k+1/2)/(j+3)*c k) z f
    (by positivity) (by
      unfold c
      field_simp
      obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le hj
      ring_nf
      nlinarith [mul_nonneg hr (sq_nonneg k), mul_nonneg hk0.le (sq_nonneg r)])
  have hr : -(k-1)/(j+3) ≤ 1 - 2*(k+2)/(j+3) := by
    field_simp; linarith
  unfold R
  rw [neg_div _ (2:ℝ)] at h
  linarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hz) hf]

def T (k j v f : ℝ) := (k+1/2)/j * (w k j * (v*f^2))
def P (k z f j : ℝ) :=
  if j < k then 0 else if j = k then A k z f else T k j (if j = k+1 then d k else c k) f
def Q (k z f j : ℝ) := if j = k+1 then A k z f / 2 else 0

lemma pp {k : ℝ} (hk : 2 ≤ k) (z f j : ℝ) :
    0 ≤ P k z f j ∧ 0 ≤ Q k z f j := by
  have hk0 : 0 < k := by linarith
  have hd : 0 ≤ d k := div_nonneg (by linarith) (by positivity)
  have hc : 0 ≤ c k := by unfold c; positivity
  have hA : 0 ≤ A k z f := by unfold A; positivity
  unfold P Q T w
  split_ifs <;> constructor <;> try positivity
  all_goals have hj : 0 < j := by linarith
  all_goals positivity

lemma tail {k j b m u : ℝ} (hk : 2 ≤ k) (hj : k+1 ≤ j)
    (hb : 0 < b) (hb' : b ≤ 1) (hm : m ≤ k - b/2) (hu : 0 ≤ u) (hu' : u ≤ m)
    (z f v v' r : ℝ) (hv : 0 ≤ v)
    (h : (k+1/2)/(j+3)*v'*f^2 ≤ R k z f j + v*f^2 + r) :
    T k (j+1) v' f ≤ H k z f j + (j-m+u)*T k j v f/(b+u) + w k j*r := by
  have hk0 : 0 < k := by linarith
  have hj0 : 0 < j := by linarith
  have hw : 0 < w k j := by unfold w; positivity
  have hs : w k j * R k z f j ≤ H k z f j := by
    rw [H,if_neg (by linarith)]
    apply mul_le_mul_of_nonneg_left _ hw.le
    have h1 : 0 ≤ (k+2)*(j-k)/(3*(j+3)) * z^2 :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)) (sq_nonneg _)
    unfold R
    field_simp at h1 ⊢
    linarith only [h1]
  have ht : T k (j+1) v' f = w k j * ((k+1/2)/(j+3)*v'*f^2) := by
    unfold T w; field_simp; ring
  have hr : j/(k+1/2) ≤ (j-m+u)/(b+u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (show 0 ≤ j-(k+1/2) by linarith) (sub_nonneg.mpr hu'),
      mul_le_mul_of_nonneg_left (show b+m ≤ k+1/2 by linarith) hj0.le]
  have hl := mul_le_mul_of_nonneg_right hr (show 0 ≤ T k j v f by unfold T; positivity)
  rw [show j/(k+1/2)*T k j v f = w k j*(v*f^2) by unfold T; field_simp,
    div_mul_eq_mul_div] at hl
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left h hw.le,hl,hs]

lemma point {k j b m u z f : ℝ} (hk : 2 ≤ k)
    (hb : 0 < b) (hb' : b ≤ 1) (hm : m ≤ k - b/2) (hu : 0 ≤ u) (hu' : u ≤ m)
    (hz : 0 ≤ z) (hf : 0 ≤ f)
    (ht : j+1 < k ∨ j+1 = k ∨ j = k ∨ j = k+1 ∨ k+2 ≤ j) :
    P k z f (j+1) + u*Q k z f (j+1)/(b+u) ≤ H k z f j +
      (j-m+u)*P k z f j/(b+u) + (j-m+u)*Q k z f j/(2*b+u) := by
  have hk0 : 0 < k := by linarith
  have hA : 0 ≤ A k z f := by unfold A; positivity
  rcases ht with ht | ht | rfl | rfl | ht
  · simp only [P,Q,H,if_pos ht,if_neg (ne_of_lt ht),if_pos (show j < k by linarith),
      if_neg (show j+1 ≠ k+1 by linarith),if_neg (show j ≠ k+1 by linarith)]
    simp; positivity
  · simp [P,Q,H,ht,show j < k by linarith, show k ≠ k+1 by linarith,show j ≠ k+1 by linarith]
  · simp only [P,Q,if_neg (show ¬ j+1 < j by linarith),if_neg (show j+1 ≠ j by linarith),
      if_neg (show j ≠ j+1 by linarith), if_true,if_neg (lt_irrefl _),mul_zero,zero_div,add_zero]
    have he : H j z f j = w j j * R j z f j := by
      unfold H R; rw [if_neg (lt_irrefl _)]; field_simp; ring
    have hi : T j (j+1) (d j) f ≤ w j j * R j z f j + A j z f/2 := by
      have h := mul_le_mul_of_nonneg_left (first j z f hk) (show 0 ≤ w j j by unfold w; positivity)
      unfold T w at h ⊢
      field_simp at h ⊢
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ j+2 by positivity)]
    have hr : A j z f/2 + u*(A j z f/2)/(b+u) ≤ (j-m+u)*A j z f/(b+u) := by
      field_simp; nlinarith only [mul_le_mul_of_nonneg_right hm hA]
    linarith only [he,hi,hr]
  · simp only [P,Q,if_neg (show ¬ k+1+1 < k by linarith),if_neg (show ¬ k+1 < k by linarith),
      if_neg (show k+1+1 ≠ k by linarith),if_neg (show k+1+1 ≠ k+1 by linarith),
      if_neg (show k+1 ≠ k by linarith),if_true,mul_zero,zero_div,add_zero]
    refine (tail hk le_rfl hb hb' hm hu hu' z f _ _ _
      (show 0 ≤ d k by unfold d; exact div_nonneg (by linarith) (by positivity))
      (second k z f hk)).trans (add_le_add le_rfl ?_)
    calc
      _ = 3/8*(f^2/(k+2)) := by unfold w; field_simp; ring
      _ ≤ 3/8*A k z f := by unfold A; nlinarith [sq_nonneg z]
      _ ≤ _ := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right (show 3*(2*b+u) ≤ 4*(k+1-m+u) by linarith) hA]
  · simp only [P,Q,if_neg (show ¬ j+1 < k by linarith),if_neg (show ¬ j < k by linarith),
      if_neg (show j+1 ≠ k by linarith),if_neg (show j+1 ≠ k+1 by linarith),
      if_neg (show j ≠ k by linarith),if_neg (show j ≠ k+1 by linarith),mul_zero,zero_div,add_zero]
    simpa only [mul_zero,add_zero] using tail hk (show k+1 ≤ j by linarith) hb hb' hm hu hu' z f
      (c k) (c k) 0 (by unfold c; positivity) (by simpa using later k z f j hk ht hz hf)

lemma gram {k : ℕ} {z f : ℝ} (hk : 2 ≤ k)
    (hb : 0 < b) (hb' : b ≤ 1) (hl : Ok b l)
    (hm : l.sum ≤ k - b/2) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    0 ≤ E l (fun j _ => H k z f j) := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hc := charge hb hb' hl b le_rfl (fun j => P k z f j) (fun j => (pp hk' z f j).1)
  have hd := charge hb hb' hl (2*b) (by linarith) (fun j => Q k z f j) (fun j => (pp hk' z f j).2)
  rw [show 2*b-b=b by ring] at hd
  have he := E_le hb' hl (fun j u => u * P k z f (↑(j+1 : ℕ)) / (b-b+u))
    (fun j _ => P k z f (↑(j+1 : ℕ))) fun j u hu _ => by
    rw [sub_self,zero_add]
    rcases hu.eq_or_lt with h | h
    · rw [← h,zero_mul,zero_div]; exact (pp hk' z f _).1
    · rw [mul_div_cancel_left₀ _ h.ne']
  have hi := E_le hb' hl _ _ (fun j u hu hu' => point hk' hb hb' hm hu hu' hz hf
    (j := j) (by norm_cast; omega))
  simp only [E_add] at hi
  simp only [Nat.cast_add,Nat.cast_one] at hc hd he
  linarith only [hc,hd,he,hi]

def F : ℕ → ℕ → ℝ → ℝ
  | 0, n, _ => if 0 < n then 1 else 0
  | j+1,n,x => (1-x)*F j n x + x*F j (n-1) x

@[fun_prop] lemma F_cont (j n : ℕ) : Continuous (F j n) := by
  induction j generalizing n with
  | zero => simp only [show F 0 n = _ by exact funext (F.eq_1 n)]; fun_prop
  | succ j ih => change Continuous (fun x => (1-x)*F j n x + x*F j (n-1) x); fun_prop

lemma F_one (j n : ℕ) : F j n 1 = if j < n then 1 else 0 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [F,ih,ih]
    simp [show j < n-1 ↔ j+1 < n by omega]

lemma F_deriv (j n : ℕ) (x : ℝ) :
    HasDerivAt (F (j+1) n) ((j+1:ℝ)*(F j (n-1) x - F j n x)) x := by
  induction j generalizing n with
  | zero =>
    have hh (m : ℕ) : HasDerivAt (F 0 m) 0 x := hasDerivAt_const _ _
    convert! (((hasDerivAt_id' x).const_sub 1).mul (hh n)).add ((hasDerivAt_id' x).mul (hh (n-1))) using 1
    · push_cast; ring
  | succ j ih =>
    convert! (((hasDerivAt_id' x).const_sub 1).mul (ih n)).add ((hasDerivAt_id' x).mul (ih (n-1))) using 1
    · simp only [F,Nat.cast_succ]; ring

def mom (s j n : ℕ) := ∫ x in (0:ℝ)..1, x^s * F j n x
lemma rec_mom (s j n : ℕ) :
    (j+s+2:ℝ)*mom s (j+1) n =
      (j+1:ℝ)*mom s j n + (if j+1 < n then 1 else 0) := by
  let G : ℝ → ℝ := fun x => x^(s+1)*F (j+1) n x
  let g : ℝ → ℝ := fun x => (j+s+2:ℝ)*(x^s*F (j+1) n x) - (j+1:ℝ)*(x^s*F j n x)
  have hg (x : ℝ) : HasDerivAt G (g x) x := by
    convert! ((hasDerivAt_pow (s+1) x).mul (F_deriv j n x)) using 1
    simp only [g,F,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun x _ => hg x) (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)
  unfold g G at hi
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    F_one,one_pow,one_mul,zero_pow (by omega),zero_mul,sub_zero] at hi
  · unfold mom; linarith only [hi]
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma moment (j n : ℕ) :
    mom 1 j n = (if n ≤ j+1 then (n:ℝ)*(n+1)/(2*(j+1)*(j+2)) else 1/2) ∧
    mom 2 j n = (if n ≤ j+1 then (n:ℝ)*(n+1)*(n+2)/(3*(j+1)*(j+2)*(j+3)) else 1/3) := by
  induction j with
  | zero =>
    unfold mom
    by_cases h : 0 < n
    · simp only [F,if_pos h,mul_one,integral_pow]
      split
      · have : n = 1 := by omega
        subst n; norm_num
      · norm_num
    · have : n = 0 := by omega
      subst n; norm_num [F]
  | succ j ih =>
    have h1 := rec_mom 1 j n
    have h2 := rec_mom 2 j n
    rw [ih.1] at h1
    rw [ih.2] at h2
    constructor
    · apply mul_left_cancel₀ (show (j+(↑(1:ℕ))+2:ℝ) ≠ 0 by positivity)
      rw [h1]; push_cast
      split_ifs with h h' h'' <;> try omega
      all_goals try rw [show n = j+2 by omega]; push_cast
      all_goals field_simp <;> ring
    · apply mul_left_cancel₀ (show (j+(↑(2:ℕ))+2:ℝ) ≠ 0 by positivity)
      rw [h2]; push_cast
      split_ifs with h h' h'' <;> try omega
      all_goals try rw [show n = j+2 by omega]; push_cast
      all_goals field_simp ; ring

def splitVal (k : ℕ) (z f : ℝ) (g : ℕ → ℝ → ℝ) (x : ℝ) :=
  x*(z^2*(1-x)*g (k+1) x + z*f*(1-2*x)*(g (k+1) x-g k x) +
    f^2*x*((g k x-g (k-1) x)-(g (k+1) x-g k x)))

def turnVal (k : ℕ) (g : ℕ → ℝ → ℝ) (x : ℝ) := x*(2*g k x - g (k+1) x)
lemma turn_int (k j : ℕ) (hk : 2 ≤ k) :
    0 ≤ ∫ x in (0:ℝ)..1, turnVal k (F j) x := by
  have he : (∫ x in (0:ℝ)..1, turnVal k (F j) x) = 2*mom 1 j k - mom 1 j (k+1) := by
    rw [show turnVal k (F j) = fun x => 2*(x^1 * F j k x) - x^1 * F j (k+1) x
      by funext; unfold turnVal; ring,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul]
    · rfl
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [he, (moment j k).1, (moment j (k+1)).1]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  split_ifs <;> try omega
  all_goals try rw [show k=j+1 by omega]
  all_goals push_cast; field_simp ; nlinarith

lemma split_int (k j : ℕ) (hk : 2 ≤ k) (z f : ℝ) :
    (∫ x in (0:ℝ)..1, splitVal k z f (F j) x) = H k z f j := by
  have he : (∫ x in (0:ℝ)..1, splitVal k z f (F j) x) =
      z^2*(mom 1 j (k+1)-mom 2 j (k+1)) +
      z*f*((mom 1 j (k+1)-mom 1 j k)-2*(mom 2 j (k+1)-mom 2 j k)) +
      f^2*((mom 2 j k-mom 2 j (k-1))-(mom 2 j (k+1)-mom 2 j k)) := by
    rw [show splitVal k z f (F j) = fun x =>
      z^2*(x^1*F j (k+1) x-x^2*F j (k+1) x) +
      z*f*((x^1*F j (k+1) x-x^1*F j k x)-2*(x^2*F j (k+1) x-x^2*F j k x)) +
      f^2*((x^2*F j k x-x^2*F j (k-1) x)-(x^2*F j (k+1) x-x^2*F j k x))
      by funext; unfold splitVal; ring]
    unfold mom
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub]
  rw [he, (moment j (k+1)).1, (moment j (k+1)).2, (moment j k).1, (moment j k).2,
    (moment j (k-1)).2]
  unfold H w A
  simp only [show (j:ℝ) < k ↔ j < k by norm_cast,show (j:ℝ)+1 = k ↔ j+1 = k by norm_cast]
  split_ifs <;> try omega
  all_goals push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
  all_goals try rw [show k=j+1 by omega] <;> push_cast
  all_goals try rw [show k=j+2 by omega] <;> push_cast
  all_goals field_simp ; ring

def M (l : List ℝ) :=
  l.foldr (fun (p : ℝ) g (n : ℕ) (x : ℝ) => (1-x*p)*g n x + x*p*g (n-1) x)
    (fun (n : ℕ) (_ : ℝ) => if 0 < n then (1 : ℝ) else 0)

lemma M_eq (l : List ℝ) (n : ℕ) (x : ℝ) :
    M l n x = E l (fun j _ => F j n x) := by
  induction l generalizing n with
  | nil => rfl
  | cons p l ih =>
    change (1-x*p)*M l n x + x*p*M l (n-1) x = _
    rw [ih, ih, E]
    simp only [F.eq_2,E_add,E_mul]
    ring

lemma swapE (l : List ℝ) (g : ℕ → ℝ → ℝ → ℝ)
    (hg : ∀ j u, Continuous (g j u)) :
    (∫ x in (0:ℝ)..1, E l (fun j u => g j u x)) =
      E l (fun j u => ∫ x in (0:ℝ)..1, g j u x) ∧
    Continuous (fun x => E l (fun j u => g j u x)) := by
  induction l generalizing g with
  | nil => exact ⟨rfl,hg _ _⟩
  | cons p l ih =>
    obtain ⟨h1,h2⟩ := ih (fun j u => g (j+1) u) (fun _ _ => hg _ _)
    obtain ⟨h3,h4⟩ := ih (fun j u => g j (u+p)) (fun _ _ => hg _ _)
    simp only [E]
    constructor
    · rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, h1, h3]
      · exact (continuous_const.mul h2).intervalIntegrable _ _
      · exact (continuous_const.mul h4).intervalIntegrable _ _
    · exact (continuous_const.mul h2).add (continuous_const.mul h4)

lemma E_sub (l : List ℝ) (h g : ℕ → ℝ → ℝ) :
    E l (fun n u => h n u - g n u) = E l h - E l g := by
  induction l generalizing h g with
  | nil => rfl
  | cons p l ih => simp only [E]; rw [ih, ih]; ring

lemma pb (l : List ℝ) (b : ℝ) (k : ℕ) (hk : 2 ≤ k) (hb : 0 < b) (hb' : b ≤ 1)
    (hl : Ok b l) (z f : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    0 ≤ (∫ x in (0:ℝ)..1, turnVal k (M l) x) ∧
      (l.sum ≤ k - b/2 → 0 ≤ ∫ x in (0:ℝ)..1, splitVal k z f (M l) x) := by
  constructor
  · have h := (swapE l (fun j _ => turnVal k (F j)) (by intros; unfold turnVal; fun_prop)).1
    simp only [turnVal,E_mul,E_sub] at h
    unfold turnVal
    simp only [M_eq]
    rw [h]
    have he : E l (fun _ _ => 0) = 0 := by
      clear hl h
      induction l with
      | nil => rfl
      | cons p l ih => simp [E,ih]
    nth_rw 1 [← he]
    exact E_le hb' hl _ _ (fun j _ _ _ => turn_int k j hk)
  · intro hm
    have h := (swapE l (fun j _ => splitVal k z f (F j)) (by intros; unfold splitVal; fun_prop)).1
    have hi (x : ℝ) : splitVal k z f (M l) x =
        E l (fun j _ => splitVal k z f (F j) x) := by
      simp only [splitVal,E_mul,E_sub,E_add,M_eq]
    simp only [hi]
    rw [h]
    simp only [split_int k _ hk]
    exact gram hk hb hb' hl hm hz hf

end Gram

open Gram

theorem solution (l : List ℝ) (b : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hb : 0 < b) (hb' : b ≤ 1) (hl : ∀ p ∈ l, 0 ≤ p ∧ p ≤ b)
    (z f : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    let g := l.foldr (fun (p : ℝ) g (n : ℕ) (x : ℝ) => (1-x*p)*g n x + x*p*g (n-1) x)
      (fun (n : ℕ) (_ : ℝ) => if 0 < n then (1 : ℝ) else 0)
    0 ≤ (∫ x in (0:ℝ)..1, x*(2*g k x - g (k+1) x)) ∧
      (l.sum ≤ k - b/2 → 0 ≤ ∫ x in (0:ℝ)..1,
        x*(z^2*(1-x)*g (k+1) x + z*f*(1-2*x)*(g (k+1) x-g k x) +
          f^2*x*((g k x-g (k-1) x)-(g (k+1) x-g k x)))) := by
  exact pb l b k hk hb hb' hl z f hz hf
