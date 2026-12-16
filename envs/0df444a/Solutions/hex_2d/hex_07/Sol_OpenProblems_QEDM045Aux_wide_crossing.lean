-- Prove2me | solution 1 for OpenProblems.QEDM045Aux.wide_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:39:49.532141+00:00
-- url     : https://prove2.me/submissions/252180ab-9b06-4a64-a916-73aa7fe0c00d

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
set_option autoImplicit false
namespace Step
noncomputable section
abbrev P := List ℤ
def ev : P → ℝ → ℝ
 | [], _ => 0
 | a::l,t => a+t*ev l t
def wt : P → ℕ
 | [] => 0
 | a::l => a.natAbs+wt l
def plus : P → P → P
 | [],r => r
 | a::l,[] => a::l
 | a::l,b::r => (a+b)::plus l r
def scale (a : ℤ) (p : P) := p.map (a * ·)
def times : P → P → P
 | [],_ => []
 | a::l,r => plus (scale a r) (0::times l r)
def dxFrom (n : ℤ) : P → P
 | [] => []
 | a::l => (n*a)::dxFrom (n+1) l
def dx (p : P) := dxFrom 1 p.tail
lemma dxev (p : P) (t : ℝ) (n : ℤ) :
    ev (dxFrom n p) t = n * ev p t + t*ev (dx p) t := by
  induction p generalizing n with
  | nil => simp [dx,dxFrom,ev]
  | cons a l ih =>
    rw [dxFrom,ev,ih,ev,show dx (a::l) = dxFrom 1 l by rfl,ih]
    push_cast
    ring
theorem ep (p q : P) (t : ℝ) : ev (plus p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a l ih => cases q <;> simp [ev,plus,ih] <;> ring
theorem es (a : ℤ) (p : P) (t : ℝ) : ev (scale a p) t = a * ev p t := by
  unfold scale
  induction p <;> simp_all [ev] <;> ring
theorem et (p q : P) (t : ℝ) : ev (times p q) t = ev p t * ev q t := by
  induction p <;> simp_all [ev,times,ep,es] <;> ring
theorem ed (p : P) (t : ℝ) : HasDerivAt (ev p) (ev (dx p) t) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a l ih =>
    rw [show dx (a::l) = dxFrom 1 l by rfl,dxev,Int.cast_one,one_mul]
    change HasDerivAt (fun x => (a:ℝ)+x*ev l x) _ _
    simpa [mul_comm] using (((hasDerivAt_id' t).mul ih).const_add (a:ℝ))
theorem ew (p : P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : |ev p t| ≤ (wt p:ℝ) := by
  induction p with
  | nil => simp [ev,wt]
  | cons a l ih =>
    rw [ev,wt,Nat.cast_add,show (a.natAbs:ℝ) = |(a:ℝ)| by rw [← Int.cast_abs, ← Int.cast_natCast,Int.natCast_natAbs]]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ih
def D : ℤ := 10^100
def val (p : P) (t : ℝ) := ev p t / D
theorem vd (p : P) (t : ℝ) : HasDerivAt (val p) (val (dx p) t) t :=
  (ed p t).div_const _
def e : ℝ := 1/10^14
theorem epos : 0 < e := by norm_num [e]
def good (p q r : P) : Prop :=
  wt (plus (scale D (dx p)) (scale (-1) (times q r))) ≤ 10^186
instance (p q r : P) : Decidable (good p q r) := by unfold good; infer_instance
theorem closeD (p q r : P) (ok : good p q r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |val (dx p) t - val q t * val r t| ≤ e := by
  have b := (ew _ ht).trans (Nat.cast_le (α := ℝ) |>.mpr ok)
  rw [ep,es,es,et] at b
  unfold val e
  have eq : (ev (dx p) t / D - ev q t / D * (ev r t / D)) =
      ((D:ℝ) * ev (dx p) t + ((-1:ℤ):ℝ) * (ev q t * ev r t)) / (D:ℝ)^2 := by
    push_cast
    field_simp [show (D:ℝ) ≠ 0 by norm_num [D]]
    <;> ring
  rw [eq,abs_div]
  exact (div_le_div_of_nonneg_right b (abs_nonneg _)).trans (by norm_num [D])
def total : P → ℤ
 | [] => 0
 | a::l => a + total l
theorem endVal (p : P) : val p 1 = (total p : ℝ)/D := by
  unfold val
  congr 1
  induction p <;> simp_all [ev,total]
theorem startVal (p : P) : val p 0 = ((p.headD 0:ℤ):ℝ)/D := by
  cases p <;> simp [val,ev]
end
end Step

namespace Step
open Real
noncomputable section
abbrev I := Set.Icc (0:ℝ) 1
theorem mvt {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (df : ∀ x, HasDerivAt f (g x) x) (h : ∀ x ∈ I, |g x| ≤ b)
    (t : ℝ) (ht : t ∈ I) : |f t - f 0| ≤ b := by
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x _ => (df x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs];exact h x hx)
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at H
  exact H.trans (mul_le_of_le_one_right hb ht.2)

def okTrig (x s c : P) := good s c (dx x) ∧ good c (scale (-1) s) (dx x)
instance (x s c : P) : Decidable (okTrig x s c) := by unfold okTrig;infer_instance
def aa (x s c : ℝ) := s*cos x-c*sin x
def bb (x s c : ℝ) := s*sin x+c*cos x-1
def frame (x s c b : ℝ) := |aa x s c| ≤ b ∧ |bb x s c| ≤ b
theorem twoterms {a b c d : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |a*c + b*d| ≤ 2*e := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc).trans ha)
    ((mul_le_of_le_one_right (abs_nonneg _) hd).trans hb)

theorem rotate (x s c : P) (ok : okTrig x s c) {b : ℝ}
    (start : frame (val x 0) (val s 0) (val c 0) b)
    (t : ℝ) (ht : t ∈ I) : frame (val x t) (val s t) (val c t) (2*e+b) := by
  let f := fun u => aa (val x u) (val s u) (val c u)
  let g := fun u => bb (val x u) (val s u) (val c u)
  let ds := fun u => val (dx s) u - val c u * val (dx x) u
  let dc := fun u => val (dx c) u + val s u * val (dx x) u
  have bounds (u : ℝ) (hu : u ∈ I) : |ds u| ≤ e ∧ |dc u| ≤ e := by
    refine ⟨closeD _ _ _ ok.1 hu,?_⟩
    have H := closeD _ _ _ ok.2 hu
    rw [show val (scale (-1) s) u = -val s u by simp [val,es,neg_div],neg_mul,sub_neg_eq_add] at H
    exact H
  have df (u : ℝ) : HasDerivAt f (ds u*cos (val x u)+dc u*(-sin (val x u))) u := by
    convert (((vd s u).mul (vd x u).cos).sub ((vd c u).mul (vd x u).sin)) using 1 <;> try rfl
    unfold ds dc
    ring
  have dg (u : ℝ) : HasDerivAt g (ds u*sin (val x u)+dc u*cos (val x u)) u := by
    convert ((((vd s u).mul (vd x u).sin).add ((vd c u).mul (vd x u).cos)).sub_const 1) using 1 <;> try rfl
    unfold ds dc
    ring
  have ep : 0 ≤ 2*e := by linarith [epos]
  have h1 := mvt ep df (fun u hu => twoterms (bounds u hu).1 (bounds u hu).2
    (abs_cos_le_one _) (by rw [abs_neg]; exact abs_sin_le_one _)) t ht
  have h2 := mvt ep dg (fun u hu => twoterms (bounds u hu).1 (bounds u hu).2
    (abs_sin_le_one _) (abs_cos_le_one _)) t ht

  have tri (z w : ℝ) : |z-w| ≤ 2*e → |w| ≤ b → |z| ≤ 2*e+b := by
    intro h k; simpa using (abs_add_le (z-w) w).trans (add_le_add h k)
  exact ⟨tri _ _ h1 start.1,tri _ _ h2 start.2⟩

def ready (x s c l j : P) :=
  okTrig [0,x.headD 0] l j ∧ l.headD 0 = 0 ∧ j.headD 0 = D ∧
  total l = s.headD 0 ∧ total j = c.headD 0 ∧ okTrig x s c
instance (x s c l j : P) : Decidable (ready x s c l j) := by unfold ready;infer_instance
theorem trig (x s c l j : P) (h : ready x s c l j) (t : ℝ) (ht : t ∈ I) :
    |val s t - sin (val x t)| ≤ 8*e ∧ |val c t - cos (val x t)| ≤ 8*e := by
  obtain ⟨h1,hl,hj,el,ej,h2⟩ := h
  have aux := rotate _ _ _ h1 (b := 0) (by
    rw [startVal,startVal,startVal,hl,hj]
    norm_num [frame,aa,bb,D]) 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [endVal,endVal,endVal,el,ej] at aux
  simp only [total,add_zero,zero_add] at aux
  have rot := rotate _ _ _ h2 (b := 2*e) (by rw [startVal,startVal,startVal]; exact aux) t ht
  generalize val x t = a, val s t = y, val c t = z at *
  obtain ⟨ha,hb⟩ := rot
  have H (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      |aa a y z * u + bb a y z * v| ≤ 8*e := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu).trans ha)
      ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hb)).trans (by linarith)
  constructor
  · convert H _ _ (abs_cos_le_one a) (abs_sin_le_one a) using 2
    unfold aa bb
    linear_combination -y * sin_sq_add_cos_sq a
  · convert H (-sin a) _ (by rw [abs_neg];exact abs_sin_le_one _) (abs_cos_le_one a) using 2
    unfold aa bb
    linear_combination -z * sin_sq_add_cos_sq a
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 1000000
lemma abc_lipschitz : LipschitzWith 2 abc := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  have hcoord : ∀ j : Fin 3, |v j - w j| ≤ dist v w := by
    intro j
    simpa [Real.dist_eq] using dist_le_pi_dist v w j
  change dist (abc v) (abc w) ≤ (2 : ℝ) * dist v w
  rw [dist_pi_le_iff (by positivity : 0 ≤ (2 : ℝ) * dist v w)]
  intro i
  fin_cases i <;> simp [abc, Real.dist_eq]
  · have h1 := Real.abs_sin_sub_sin_le (v 2) (w 2)
    have h2 := Real.abs_cos_sub_cos_le (v 1) (w 1)
    have h1' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have h2' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have hsum := abs_add_le (Real.sin (v 2) - Real.sin (w 2))
      (Real.cos (v 1) - Real.cos (w 1))
    have heq : Real.sin (v 2) + Real.cos (v 1) - (Real.sin (w 2) + Real.cos (w 1))
        = (Real.sin (v 2) - Real.sin (w 2)) + (Real.cos (v 1) - Real.cos (w 1)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 0) (w 0)
    have h2 := Real.abs_cos_sub_cos_le (v 2) (w 2)
    have h1' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have h2' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have hsum := abs_add_le (Real.sin (v 0) - Real.sin (w 0))
      (Real.cos (v 2) - Real.cos (w 2))
    have heq : Real.sin (v 0) + Real.cos (v 2) - (Real.sin (w 0) + Real.cos (w 2))
        = (Real.sin (v 0) - Real.sin (w 0)) + (Real.cos (v 2) - Real.cos (w 2)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 1) (w 1)
    have h2 := Real.abs_cos_sub_cos_le (v 0) (w 0)
    have h1' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have h2' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have hsum := abs_add_le (Real.sin (v 1) - Real.sin (w 1))
      (Real.cos (v 0) - Real.cos (w 0))
    have heq : Real.sin (v 1) + Real.cos (v 0) - (Real.sin (w 1) + Real.cos (w 0))
        = (Real.sin (v 1) - Real.sin (w 1)) + (Real.cos (v 0) - Real.cos (w 0)) := by ring
    rw [heq]
    linarith

lemma lip (x y : R3) : ‖abc x - abc y‖ ≤ 2 * ‖x-y‖ := by
  simpa [dist_eq_norm] using abc_lipschitz.dist_le_mul x y

lemma stability {f g : ℝ → R3} {b : ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (z : f 0 = 0)
    (h : ∀ x ∈ I, ‖g x‖ ≤ b + 0.502*‖f x‖)
    (t : ℝ) (ht : t ∈ I) : ‖f t‖ ≤ 2.1*b := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨m,hm,mx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) cf.norm.continuousOn
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x _ => (df x).hasDerivWithinAt)
    (C := b+0.502*‖f m‖) (fun x hx => (h x hx).trans (by
      have hx' : ‖f x‖ ≤ ‖f m‖ := mx hx
      linarith))
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) hm
  rw [z,sub_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg hm.1] at H
  have hm' := H.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (h m hm)) hm.2)
  exact (show ‖f t‖ ≤ ‖f m‖ from mx ht).trans (by linarith [norm_nonneg (f m)])

variable {Φ : ℝ → R3 → R3}
lemma trajectory (hf : IsABCFlow Φ) (h : ℝ) (p : R3) (t : ℝ) :
    HasDerivAt (fun s => Φ (h*s) p) (h • abc (Φ (h*t) p)) t := by
  convert (((hf p).2 (h*t)).scomp t ((hasDerivAt_id' t).const_mul h)) using 1 <;> first | rfl | simp

abbrev Triple := Fin 3 → P
def curve (x : Triple) (t : ℝ) : R3 := fun i => val (x i) t
def slope (x : Triple) (t : ℝ) : R3 := fun i => val (dx (x i)) t
def certify (H : ℤ) (x s c l j : Triple) :=
  ∀ i : Fin 3, ready (x i) (s i) (c i) (l i) (j i) ∧
    good (x i) [H] (plus (s (i-1)) (c (i+1)))
instance (H : ℤ) (x s c l j : Triple) : Decidable (certify H x s c l j) := by
  unfold certify; infer_instance

lemma approximate (hf : IsABCFlow Φ) (H : ℤ) (x s c l j : Triple)
    (ok : certify H x s c l j) (h : ℝ) (heq : h = (H:ℝ)/D)
    (hh : h ∈ Set.Icc (0:ℝ) (0.251)) :
    ‖Φ h (curve x 0) - curve x 1‖ ≤ 11*e := by
  let F := fun t => Φ (h*t) (curve x 0)
  have dv (t : ℝ) : HasDerivAt (curve x) (slope x t) t :=
    hasDerivAt_pi.mpr fun i => vd (x i) t
  have approx (t : ℝ) (ht : t ∈ I) : ‖slope x t - h • abc (curve x t)‖ ≤ 5.1*e := by
    rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 5.1*e)]
    intro i
    have A := closeD _ _ _ (ok i).2 ht
    rw [show val [H] t = h by simp [val,ev,heq],
      show val (plus (s (i-1)) (c (i+1))) t = val (s (i-1)) t + val (c (i+1)) t
        by simp [val,ep,add_div]] at A
    have S := (trig _ _ _ _ _ (ok (i-1)).1 _ ht).1
    have C := (trig _ _ _ _ _ (ok (i+1)).1 _ ht).2
    have eq : abc (curve x t) i =
        Real.sin (val (x (i-1)) t) + Real.cos (val (x (i+1)) t) := by
      fin_cases i <;> rfl
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eq,Real.norm_eq_abs]
    have hg := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add S C)) hh.1
    rw [← abs_of_nonneg hh.1,← abs_mul] at hg
    have lim := mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ 8*e+8*e by linarith [epos])
    rw [abs_of_nonneg hh.1] at hg
    change |val (dx (x i)) t - _| ≤ _
    rw [abs_le] at A ⊢
    have K := abs_le.mp (hg.trans lim)
    constructor <;> linarith [epos]
  have bound (t : ℝ) (ht : t ∈ I) :
      ‖h • abc (F t) - slope x t‖ ≤ 5.1*e + 0.502*‖F t - curve x t‖ := by
    have J := dist_triangle (h • abc (F t)) (h • abc (curve x t)) (slope x t)
    simp only [dist_eq_norm] at J
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1,
      norm_sub_rev (h • abc (curve x t))] at J
    have M := mul_le_mul hh.2 (lip (F t) (curve x t)) (norm_nonneg _) (by norm_num)
    linarith [approx t ht]
  have R := stability (f := fun t => F t - curve x t) (g := fun t => h • abc (F t) - slope x t)
    (fun t => (trajectory hf h _ t).sub (dv t)) (by simp [F,(hf _).1]) bound 1
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [F,mul_one] at R
  linarith [epos]
end
end Step

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 1500000
def mix (u v : ℝ) (p a b : R3) := p + u • (a-p) + v • (b-p)
def mix1 (u v p a b : ℝ) := p + u*(a-p) + v*(b-p)
def r : ℝ := 1/10^7
theorem rpos : 0 < r := by norm_num [r]
theorem scale_le {u : ℝ} (hu : |u| ≤ 1) (p : R3) : ‖u • p‖ ≤ ‖p‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hu
lemma mixNear {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3) :
    ‖mix u v p a b-p‖ ≤ ‖a-p‖+‖b-p‖ := by
  rw [show mix u v p a b-p=v • (b-p)+u • (a-p) by unfold mix; abel]
  exact (norm_add_le _ _).trans (add_le_add (scale_le hv _) (scale_le hu _)) |>.trans (le_of_eq (add_comm _ _))
lemma scalarTaylor (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
    (lg : ∀ a b, |g a-g b| ≤ |a-b|) (x y : ℝ) (sm : |y-x| ≤ 2.4*r) :
    |f y - f x - g x*(y-x)| ≤ 6*e := by
  let z := fun t : ℝ => x + t*(y-x)
  have dz (t : ℝ) : HasDerivAt z (y-x) t := by
    simpa [z] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  have h := mvt (by linarith [epos] : 0 ≤ 6*e) (f := fun t => f (z t) - t*(g x*(y-x)))
    (g := fun t => g (z t)*(y-x) - 1*(g x*(y-x)))
    (fun t => ((df _).comp t (dz t)).sub ((hasDerivAt_id' _).mul_const _))
    (by
      intro t ht
      rw [one_mul,← sub_mul,abs_mul]
      have le : |z t - x| ≤ 2.4*r := by
        rw [show z t-x=t*(y-x) by unfold z;ring,abs_mul,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans sm
      exact (mul_le_mul ((lg _ _).trans le) sm (abs_nonneg _) (by linarith [rpos] : 0 ≤ 2.4*r)).trans (by norm_num [r,e]))
    1 (Set.right_mem_Icc.mpr zero_le_one)
  simp [z] at h
  rw [sub_right_comm]; exact h
lemma scalarMix (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
    (lg : ∀ a b, |g a-g b| ≤ |a-b|) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (p a b : ℝ) (ha : |a-p| ≤ 2.4*r) (hb : |b-p| ≤ 2.4*r) (hm : |mix1 u v p a b-p| ≤ 2.4*r) :
    |f (mix1 u v p a b) - mix1 u v (f p) (f a) (f b)| ≤ 18*e := by
  let err := fun x => f x - f p - g p*(x-p)
  have H (x t : ℝ) (ht : |t| ≤ 1) (hx : |x-p| ≤ 2.4*r) : |t*err x| ≤ 6*e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (scalarTaylor f g df lg _ _ hx)
  have A := abs_le.mp (H a u hu ha)
  have B := abs_le.mp (H b v hv hb)
  have M := abs_le.mp (scalarTaylor f g df lg _ _ hm)
  unfold err at *
  unfold mix1 at *
  rw [abs_le]
  constructor <;> linarith

lemma fieldMix {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3)
    (ha : ‖a-p‖ ≤ 2.4*r/2) (hb : ‖b-p‖ ≤ 2.4*r/2) :
    ‖abc (mix u v p a b) - mix u v (abc p) (abc a) (abc b)‖ ≤ 36*e := by
  have hq (z : R3) (hz : ‖z-p‖ ≤ 2.4*r) (i : Fin 3) : |z i - p i| ≤ 2.4*r :=
    (show |z i - p i| ≤ ‖z-p‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z-p) i).trans hz
  have hk (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
      (lg : ∀ a b, |g a-g b| ≤ |a-b|) (i : Fin 3) :
      |f (mix u v p a b i) - mix1 u v (f (p i)) (f (a i)) (f (b i))| ≤ 18*e :=
    scalarMix f g df lg hu hv _ _ _ (hq a (by linarith [rpos]) i)
      (hq b (by linarith [rpos]) i) (hq (mix u v p a b) ((mixNear hu hv p a b).trans (by linarith)) i)
  rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 36*e)]
  intro i
  have S := abs_le.mp (hk _ _ Real.hasDerivAt_sin Real.abs_cos_sub_cos_le (i-1))
  have C := abs_le.mp (hk _ _ Real.hasDerivAt_cos (by
    intro a b; simp only [neg_sub_neg,abs_sub_comm (Real.sin b)];exact Real.abs_sin_sub_sin_le a b) (i+1))
  have formula (z : R3) : abc z i = Real.sin (z (i-1))+Real.cos (z (i+1)) := by fin_cases i <;> rfl
  rw [Real.norm_eq_abs,Pi.sub_apply,formula]
  change |_ - mix1 u v (abc p i) (abc a i) (abc b i)| ≤ _
  rw [formula,formula,formula,abs_le]
  unfold mix1 at *
  constructor <;> linarith
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 1500000

lemma bound (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ) (ht : 0 ≤ t) (x y : R3) :
    dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (2*t) := by
  have ct (z : R3) : Continuous (fun a => Φ a z) :=
    continuous_iff_continuousAt.mpr fun a => ((h z).2 a).continuousAt
  have H := dist_le_of_trajectories_ODE (v := fun _ => abc) (K := 2)
    (f := fun a => Φ a x) (g := fun a => Φ a y) (a := 0) (b := t) (δ := dist x y)
    (fun _ => abc_lipschitz) (ct x).continuousOn (fun a _ => ((h x).2 a).hasDerivWithinAt)
    (ct y).continuousOn (fun a _ => ((h y).2 a).hasDerivWithinAt)
    (by rw [(h x).1,(h y).1]) t ⟨ht,le_rfl⟩
  simpa using H

lemma nearFlow {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) (p a : R3)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (0.251)) : ‖Φ t a - Φ t p‖ ≤ 2.1 * ‖a-p‖ := by
  have H := bound Φ hf t ht.1 a p
  rw [dist_eq_norm,dist_eq_norm] at H
  have E := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2*t by linarith [ht.1])
    (show 2*t < 1 by linarith [ht.2])
  have G : Real.exp (2*t) ≤ 2.1 := E.trans (by
    rw [div_le_iff₀ (by linarith [ht.2] : 0 < 1-2*t)]
    linarith [ht.2])
  exact H.trans ((mul_le_mul_of_nonneg_left G (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))

lemma flowMix {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3) (ha : ‖a-p‖ ≤ 0.55*r)
    (hb : ‖b-p‖ ≤ 0.55*r) (h : ℝ) (hh : h ∈ Set.Icc (0:ℝ) (0.251)) :
    ‖Φ h (mix u v p a b) - mix u v (Φ h p) (Φ h a) (Φ h b)‖ ≤ 21*e := by
  let X := mix u v p a b
  let F := fun t => Φ (h*t)
  let Y := fun t => mix u v (F t p) (F t a) (F t b)
  let Z := fun t => mix u v (abc (F t p)) (abc (F t a)) (abc (F t b))
  have df (t : ℝ) : HasDerivAt (fun t => F t X - Y t) (h • (abc (F t X) - Z t)) t := by
    have dp := trajectory hf h p t
    have da := trajectory hf h a t
    have db := trajectory hf h b t
    convert (trajectory hf h X t).sub ((dp.add ((da.sub dp).const_smul u)).add
      ((db.sub dp).const_smul v)) using 1 <;> try rfl
    simp only [F,Z,mix,smul_add,smul_sub,smul_comm h u,smul_comm h v]
  have lim (t : ℝ) (ht : t ∈ I) :
      ‖h • (abc (F t X) - Z t)‖ ≤ 9.1*e + 0.502*‖F t X - Y t‖ := by
    have time : h*t ∈ Set.Icc (0:ℝ) (0.251) :=
      ⟨mul_nonneg hh.1 ht.1,(mul_le_of_le_one_right hh.1 ht.2).trans hh.2⟩
    have mixb : ‖abc (Y t) - Z t‖ ≤ 36*e := fieldMix hu hv _ _ _
      ((nearFlow hf _ _ _ time).trans (by linarith [rpos])) ((nearFlow hf _ _ _ time).trans (by linarith [rpos]))
    have tri := dist_triangle (abc (F t X)) (abc (Y t)) (Z t)
    simp only [dist_eq_norm] at tri
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1]
    linarith [epos,lip (F t X) (Y t),mul_le_mul_of_nonneg_right hh.2 (norm_nonneg (abc (F t X)-Z t))]
  have zero : F 0 X - Y 0 = 0 := by
    simp only [F,Y,mul_zero,(hf _).1]
    exact sub_self _
  have H := stability df zero lim 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [F,Y,X,mul_one] at H
  linarith [epos]

lemma mixError {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b x y z : R3)
    (hp : ‖p-x‖ ≤ 11*e) (ha : ‖a-y‖ ≤ 11*e) (hb : ‖b-z‖ ≤ 11*e) :
    ‖mix u v p a b - mix u v x y z‖ ≤ 55*e := by
  have eq : mix u v p a b - mix u v x y z =
      (p-x) + u • ((a-y)-(p-x)) + v • ((b-z)-(p-x)) := by
    simp only [mix,smul_sub]; abel
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (scale_le hv _)).trans
  linarith [scale_le hu ((a-y)-(p-x)),norm_sub_le (a-y) (p-x),norm_sub_le (b-z) (p-x)]
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
def dot (m x : R3) : ℝ := m 0*x 0 + m 1*x 1 + m 2*x 2
def size (m : R3) := |m 0|+|m 1|+|m 2|
lemma coord (x : R3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm x i
lemma dsub (m x y : R3) : dot m (x-y) = dot m x-dot m y := by
  simp only [dot,Pi.sub_apply];ring
lemma dbound (m x : R3) : |dot m x| ≤ size m * ‖x‖ := by
  unfold dot size
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (coord x 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (coord x 1) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (coord x 2) (abs_nonneg _))
lemma dotMix (m p a b d : R3) (u v : ℝ) :
    dot m (mix u v p a b - d) =
    dot m (p-d) + u*dot m (a-p) + v*dot m (b-p) := by
  simp only [mix,dot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def rowTest (m p a b d : R3) (s t δ : ℝ) :=
  |dot m (p-d)| + |dot m (a-p)-s| + |dot m (b-p)-t| ≤ δ

lemma rowCtrl {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {m p a b d : R3} {s t δ : ℝ}
    (ok : rowTest m p a b d s t δ) (x : R3) (er : ‖x - mix u v p a b‖ ≤ 76*e) :
    |dot m (x-d) - (u*s+v*t)| ≤ size m * (76*e) + δ := by
  have H (a : ℝ) {b : ℝ} (hb : |b| ≤ 1) : |b*a| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb
  have tri := (abs_add_le (dot m (p-d) + u*(dot m (a-p)-s)) (v*(dot m (b-p)-t))).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (H _ hu))) (H _ hv)).trans ok)
  have D := (dbound m _).trans (mul_le_mul_of_nonneg_left er
    (show 0 ≤ size m by unfold size; positivity))
  apply le_trans _ ((abs_add_le _ _).trans (add_le_add D tri))
  rw [dsub m x (mix u v p a b)]
  simp only [dsub,mix,dot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact le_of_eq (congrArg abs (by ring))
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 6000000

structure Rect where
  p : R3
  a : R3
  b : R3
  xrow : R3

def box (p a b : R3) : Set R3 :=
  {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}

def Rect.region (R : Rect) := box R.p R.a R.b
def Rect.horizontal (R : Rect) (x : R3) := dot R.xrow (x - R.p)

def Link (Φ : ℝ → R3 → R3) (A B : Rect) (h : ℝ) : Prop :=
  ∃ F : R3 → R3, ContinuousOn F A.region ∧ ∀ x ∈ A.region,
    (A.horizontal x = -1 → B.horizontal (F x) ≤ -1) ∧
    (A.horizontal x = 1 → 1 ≤ B.horizontal (F x)) ∧
    (|B.horizontal (F x)| ≤ 1 → F x ∈ B.region) ∧
    ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x

lemma velClose {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) (h : ℝ)
    (T : ℤ) (x0 s0 c0 l0 j0 : Triple)
    (p0 y0 vel : R3) (ok0 : certify T x0 s0 c0 l0 j0)
    (samp : ‖Φ h p0 - y0‖ ≤ 11*e) (end0 : curve x0 1 = y0)
    (velEq : ∀ i : Fin 3, vel i = val (s0 (i-1)) 1 + val (c0 (i+1)) 1) :
    ‖abc (Φ h p0) - vel‖ ≤ 38*e := by
  have aux : ‖abc y0 - vel‖ ≤ 16*e := by
    rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 16*e)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,velEq,← end0]
    have eq : abc (curve x0 1) i =
      Real.sin (val (x0 (i-1)) 1) + Real.cos (val (x0 (i+1)) 1) := by fin_cases i <;> rfl
    rw [eq,abs_le]
    have E := Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    have H := abs_le.mp (trig _ _ _ _ _ (ok0 (i-1)).1 1 E).1
    have G := abs_le.mp (trig _ _ _ _ _ (ok0 (i+1)).1 1 E).2
    constructor <;> linarith
  have K := dist_triangle (abc (Φ h p0)) (abc y0) vel
  simp only [dist_eq_norm] at K
  linarith [lip (Φ h p0) y0,samp]

lemma speed (x : R3) : ‖abc x‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs,show abc x i = Real.sin (x (i-1))+Real.cos (x (i+1)) by fin_cases i <;> rfl]
  exact (abs_add_le _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)).trans (by norm_num))

lemma move {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) (x : R3) (s t : ℝ) :
    ‖Φ t x - Φ s x‖ ≤ 2*|t-s| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a => Φ a x) (f' := fun a => abc (Φ a x))
    (fun a _ => ((hf x).2 a).hasDerivWithinAt) (fun _ _ => speed _)
    (convex_univ) (Set.mem_univ s) (Set.mem_univ t)


open Classical
theorem verify (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ)
    (p0 inA inB ix dst b0 b1 mx b2 my mz p1 p2 y0 y1 y2 vel : R3) (h : ℝ)
    (H : 0 < h-r ∧ h+r < 0.251)
    (samp0 : ‖Φ h p0 - y0‖ ≤ 11*e) (samp1 : ‖Φ h p1 - y1‖ ≤ 11*e)
    (samp2 : ‖Φ h p2 - y2‖ ≤ 11*e)
    (vc : ‖abc (Φ h p0) - vel‖ ≤ 38*e)
    (tiny1 : ‖p1 - p0‖ ≤ 0.55*r) (tiny2 : ‖p2 - p0‖ ≤ 0.55*r)
    (checkmx : rowTest mx y0 y1 y2 dst 1.027 0 0.008 ∧ size mx ≤ 7000000000 ∧ |dot mx vel| ≤ 1)
    (checkmy : rowTest my y0 y1 y2 dst 0 0.974 0.008 ∧ size my ≤ 7000000000 ∧ |dot my vel| ≤ 1)
    (checkmz : rowTest mz y0 y1 y2 dst 0 0 (3/10^8) ∧ size mz ≤ 2 ∧ 0.37 ≤ dot mz vel)
    (e1 : p1 - p0 = inA) (e2 : p2 - p0 = inB)
    (horiz : ∀ u v : ℝ, dot ix (mix u v p0 p1 p2 - p0) = u)
    (recover : ∀ x : R3, x = dot mx x • b0 + dot my x • b1 + dot mz x • b2) :
    Link Φ ⟨p0,inA,inB,ix⟩ ⟨dst,b0,b1,mx⟩ h := by
  change ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x
  have inCoords (u v : ℝ) : mix u v p0 p1 p2 = p0 + u • inA + v • inB := by rw [mix,e1,e2]
  have hlim : h ∈ Set.Icc (0:ℝ) (0.251) := by constructor <;> linarith [rpos]
  let source : Set R3 := {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = mix u v p0 p1 p2}
  let window := Set.Icc (h-r) (h+r)
  have hmem : h ∈ window := by unfold window; constructor <;> linarith [rpos]
  have limits (t : ℝ) (ht : t ∈ window) : t ∈ Set.Icc (0:ℝ) (0.251) := by

    exact ⟨H.1.le.trans ht.1,ht.2.trans H.2.le⟩


  have sampleMix {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      ‖Φ h (mix u v p0 p1 p2) - mix u v y0 y1 y2‖ ≤ 76*e := by
    have H := dist_triangle (Φ h (mix u v p0 p1 p2))
      (mix u v (Φ h p0) (Φ h p1) (Φ h p2)) (mix u v y0 y1 y2)
    simp only [dist_eq_norm] at H
    linarith [flowMix hf hu hv p0 p1 p2 tiny1 tiny2 h hlim,
      mixError hu hv _ _ _ _ _ _ (samp0) (samp1) (samp2)]

  have tube (x : R3) (hx : x ∈ source) (t : ℝ) (ht : t ∈ window) :
      ‖abc (Φ t x) - vel‖ ≤ 1/10^6 := by
    have small : ‖x-p0‖ ≤ 1.1*r := by
      obtain ⟨u,v,hu,hv,rfl⟩ := hx
      exact (mixNear hu hv _ _ _).trans (by linarith [tiny1,tiny2])
    have diff : |t-h| ≤ r := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
    have A := dist_triangle (Φ t x) (Φ h x) (Φ h p0)
    have B := dist_triangle (abc (Φ t x)) (abc (Φ h p0)) vel
    simp only [dist_eq_norm] at A B
    have K : 9*r+38*e ≤ 1/10^6 := by norm_num [r,e]
    linarith [lip (Φ t x) (Φ h p0),move hf x h t,nearFlow hf p0 x h hlim,vc,rpos]

  have rowSpeed (x : R3) (hx : x ∈ source)
      (m : R3) (sm : size m ≤ 7000000000) (sv : |dot m vel| ≤ 1) (t : ℝ) (ht : t ∈ window) :
      |dot m (abc (Φ t x))| ≤ 7001 := by
    have H := (dbound m _).trans (mul_le_mul sm (tube x hx t ht) (norm_nonneg _) (by norm_num))
    rw [dsub,abs_le] at H
    rw [abs_le] at sv ⊢
    constructor <;> linarith

  have normalSpeed (x : R3) (hx : x ∈ source)
      (t : ℝ) (ht : t ∈ window) : 1/3 ≤ dot mz (abc (Φ t x)) := by
    have H := (dbound mz _).trans (mul_le_mul checkmz.2.1 (tube x hx t ht) (norm_nonneg _) (by norm_num))
    rw [dsub,abs_le] at H
    linarith [checkmz.2.2]
  let view (x m : R3) (t : ℝ) := dot m (Φ t x - dst)

  have dv (x m : R3) (t : ℝ) :
      HasDerivAt (view x m) (dot m (abc (Φ t x))) t := by
    have c (i : Fin 3) := ((hasDerivAt_pi.mp ((hf x).2 t) i).sub_const (dst i)).const_mul (m i)
    exact ((c 0).add (c 1)).add (c 2)

  have rise (x : R3) (hx : x ∈ source) (s t : ℝ)
      (hs : s ∈ window) (ht : t ∈ window) (st : s ≤ t) :
      (t-s)/3 ≤ view x mz t - view x mz s := by
    rcases st.eq_or_lt with eq|lt
    · subst t; simp
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope _ _ lt
      (fun u _ => (dv x mz u).continuousAt.continuousWithinAt) (fun u _ => dv x mz u)
    have bound := normalSpeed x hx c ⟨hs.1.trans hc.1.le,hc.2.le.trans ht.2⟩
    rw [e,le_div_iff₀ (sub_pos.mpr lt)] at bound
    linarith

  have along (x : R3) (hx : x ∈ source)
      (m : R3) (sm : size m ≤ 7000000000) (sv : |dot m vel| ≤ 1)
      (t : ℝ) (ht : t ∈ window) : |view x m t - view x m h| ≤ 0.001 := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := view x m) (f' := fun a => dot m (abc (Φ a x)))
      (fun a _ => (dv x m a).hasDerivWithinAt)
      (C := 7001) (fun a ha => by rw [Real.norm_eq_abs]; exact rowSpeed x hx m sm sv a ha)
      (convex_Icc _ _) hmem ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at H
    have diff : |t-h| ≤ r := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
    exact H.trans ((mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ) ≤ 7001)).trans (by norm_num [r]))

  have rootExists (x : R3) (hx : x ∈ source) :
      ∃ t ∈ window, view x mz t = 0 := by
    have lim : |view x mz h| ≤ 3.1/10^8 := by
      obtain ⟨u,v,hu,hv,rfl⟩ := hx
      have H := rowCtrl hu hv checkmz.1 _ (sampleMix hu hv)
      simp only [mul_zero,add_zero,sub_zero] at H
      exact H.trans (by unfold e; linarith [checkmz.2.1])
    have ord : h-r ≤ h+r := by linarith [rpos]
    have lo := rise x hx _ _ (Set.left_mem_Icc.mpr ord) hmem hmem.1
    have hi := rise x hx _ _ hmem (Set.right_mem_Icc.mpr ord) hmem.2
    refine intermediate_value_Icc ord
      (f := view x mz) (fun u _ => (dv x mz u).continuousAt.continuousWithinAt) ?_
    rw [abs_le] at lim
    change 0 ∈ Set.Icc _ _
    unfold r at lo hi ⊢
    constructor <;> linarith

  have timeControl (x : R3) (hx : x ∈ source)
      (s t : ℝ) (hs : s ∈ window) (ht : t ∈ window) :
      |t-s| ≤ 3*|view x mz t - view x mz s| := by
    rcases le_total s t with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      linarith [rise x hx _ _ hs ht l, le_abs_self (view x mz t - view x mz s)]
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [rise x hx _ _ ht hs l, neg_le_abs (view x mz t - view x mz s)]

  let τ (x : R3) :=
    if hh : x ∈ source then (rootExists x hh).choose else 0
  have hits {x : R3} (hx : x ∈ source) :
      τ x ∈ window ∧ view x mz (τ x) = 0 := by
    unfold τ; rw [dif_pos hx]
    exact (rootExists x hx).choose_spec

  have timeLip {x y : R3} (hx : x ∈ source) (hy : y ∈ source) :
      |τ x - τ y| ≤ 13*‖x-y‖ := by
    obtain ⟨s,es⟩ := hits hx
    obtain ⟨t,et⟩ := hits hy
    have H := timeControl x hx _ _ t s
    have G := (dbound mz _).trans (mul_le_mul checkmz.2.1
      (nearFlow hf y x _ (limits _ t)) (norm_nonneg _) (by norm_num))
    rw [show dot mz (Φ (τ y) x - Φ (τ y) y) =
      view x mz (τ y) - view y mz (τ y) by simp [view,dsub],et,sub_zero] at G
    rw [es,zero_sub,abs_neg] at H
    linarith [norm_nonneg (x-y)]

  let hit (x : R3) := Φ (τ x) x
  have continuousHit : ContinuousOn (hit) source := by
    apply LipschitzOnWith.continuousOn (K := 29)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have tri := dist_triangle (hit x) (Φ (τ y) x) (hit y)
    unfold hit at tri ⊢
    simp only [dist_eq_norm] at tri ⊢
    norm_num
    linarith [nearFlow hf y x _ (limits _ (hits hy).1),move hf x (τ y) (τ x),timeLip hx hy,norm_nonneg (x-y)]
  have sourceBox : box p0 inA inB = source := by
    ext x; simp only [source,box,Set.mem_ofPred_eq,inCoords]

  rw [sourceBox]
  refine ⟨hit,continuousHit,?_⟩
  intro x hx
  obtain ⟨ht,root⟩ := hits hx
  have offX := along x hx mx checkmx.2.1 checkmx.2.2 _ ht
  have offY := along x hx my checkmy.2.1 checkmy.2.2 _ ht
  obtain ⟨u,v,hu,hv,eq⟩ := hx
  have X : |view x mx h - (u*1.027+v*0)| ≤ 0.014 := by
    rw [eq]
    exact (rowCtrl hu hv checkmx.1 _ (sampleMix hu hv)).trans
      (by unfold e; linarith [checkmx.2.1])
  have Y : |view x my h - (u*0+v*0.974)| ≤ 0.014 := by
    rw [eq]
    exact (rowCtrl hu hv checkmy.1 _ (sampleMix hu hv)).trans
      (by unfold e; linarith [checkmy.2.1])
  have inU : dot ix (x-p0) = u := by rw [eq,horiz]
  have outV : |dot my (hit x - dst)| ≤ 1 := by
    change |view x my (τ x)| ≤ 1
    rw [abs_le] at Y offY hv ⊢
    constructor <;> linarith
  rw [abs_le] at X offX
  refine ⟨?_,?_,?_,τ x,ht,rfl⟩
  · intro hu'
    change view x mx (τ x) ≤ -1
    linarith
  · intro hu'
    change 1 ≤ view x mx (τ x)
    linarith
  · intro ux
    refine ⟨_,_,ux,outV,?_⟩
    have H := recover (hit x-dst)
    change dot mz (hit x-dst) = 0 at root
    rw [root,zero_smul,add_zero] at H
    exact sub_eq_iff_eq_add'.mp H |>.trans (by abel)

end
end Step
open OpenProblems.QEDM045
theorem solution (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ)
    (p0 inA inB ix dst b0 b1 mx b2 my mz p1 p2 y0 y1 y2 vel : R3) (h : ℝ)
    :
    let r : ℝ := 1/10^7
    let e : ℝ := 1/10^14
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let size := fun m : R3 => |m 0|+|m 1|+|m 2|
    let mix := fun (u v : ℝ) (p a b : R3) => p + u • (a-p) + v • (b-p)
    let rowTest := fun (m p a b d : R3) (s t δ : ℝ) =>
      |dot m (p-d)| + |dot m (a-p)-s| + |dot m (b-p)-t| ≤ δ
    let box := fun p a b : R3 => {x : R3 | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}
    (0 < h-r ∧ h+r < 0.251) →
    (‖Φ h p0 - y0‖ ≤ 11*e) →
    (‖Φ h p1 - y1‖ ≤ 11*e) →
    (‖Φ h p2 - y2‖ ≤ 11*e) →
    (‖abc (Φ h p0) - vel‖ ≤ 38*e) →
    (‖p1 - p0‖ ≤ 0.55*r) →
    (‖p2 - p0‖ ≤ 0.55*r) →
    (rowTest mx y0 y1 y2 dst 1.027 0 0.008 ∧ size mx ≤ 7000000000 ∧ |dot mx vel| ≤ 1) →
    (rowTest my y0 y1 y2 dst 0 0.974 0.008 ∧ size my ≤ 7000000000 ∧ |dot my vel| ≤ 1) →
    (rowTest mz y0 y1 y2 dst 0 0 (3/10^8) ∧ size mz ≤ 2 ∧ 0.37 ≤ dot mz vel) →
    (p1 - p0 = inA) →
    (p2 - p0 = inB) →
    (∀ u v : ℝ, dot ix (mix u v p0 p1 p2 - p0) = u) →
    (∀ x : R3, x = dot mx x • b0 + dot my x • b1 + dot mz x • b2) →
    ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x := by
  exact Step.verify Φ hf p0 inA inB ix dst b0 b1 mx b2 my mz p1 p2 y0 y1 y2 vel h
