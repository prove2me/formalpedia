-- Prove2me | solution 3 for OpenProblems.QEDM045.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:20:53.101397+00:00
-- url     : https://prove2.me/submissions/8a273bbe-953a-4e56-a6ae-1065c03c7c24
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_63.hex_c4.Thm_OpenProblems_QEDM045Aux_short_return
import Theorems.hex_92.hex_6f.Thm_OpenProblems_QEDM045Aux_long_return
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
namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 2000000

private lemma cutArc (g : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (cg : ContinuousOn g (Set.Icc a b)) (left : g a ≤ -1) (right : 1 ≤ g b) :
    ∃ l r, l ≤ r ∧ Set.Icc l r ⊆ Set.Icc a b ∧ g l = -1 ∧ g r = 1 ∧
      ∀ t ∈ Set.Icc l r, |g t| ≤ 1 := by
  have level (c : ℝ) : IsCompact (Set.Icc a b ∩ g ⁻¹' {c}) :=
    isCompact_Icc.inter_right (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      |>.of_isClosed_subset (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        (fun x hx => ⟨hx.1,hx⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc ab cg (show (1:ℝ) ∈ Set.Icc (g a) (g b) from ⟨by linarith,right⟩)
  obtain ⟨r,hr,first⟩ := (level 1).exists_isLeast ⟨v,hv,ev⟩
  have er : g r = 1 := hr.2
  have ar := hr.1.1
  have rb := hr.1.2
  have ca := cg.mono (Set.Icc_subset_Icc le_rfl rb)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ar ca (show (-1:ℝ) ∈ Set.Icc (g a) (g r) from ⟨left,by linarith⟩)
  obtain ⟨l,hl,last⟩ := ((level (-1)).inter_right (isClosed_Iic (a := r))).exists_isGreatest
    ⟨w,⟨⟨hw.1,hw.2.trans rb⟩,ew⟩,hw.2⟩
  have lr : l ≤ r := hl.2
  have el : g l = -1 := hl.1.2
  have al := hl.1.1.1
  refine ⟨l,r,lr,Set.Icc_subset_Icc al rb,el,er,?_⟩
  rintro t ⟨lt,tr⟩
  rw [abs_le]
  constructor
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc tr
      (cg.mono (Set.Icc_subset_Icc (al.trans lt) rb))
      (show (-1:ℝ) ∈ Set.Icc (g t) (g r) from ⟨bad.le,by linarith⟩)
    have sl : s ≤ l := last ⟨⟨⟨al.trans (lt.trans hs.1),hs.2.trans rb⟩,es⟩,hs.2⟩
    rw [le_antisymm hs.1 (sl.trans lt)] at bad
    linarith
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc (al.trans lt)
      (cg.mono (Set.Icc_subset_Icc le_rfl (tr.trans rb)))
      (show (1:ℝ) ∈ Set.Icc (g a) (g t) from ⟨by linarith,bad.le⟩)
    have rs : r ≤ s := first ⟨⟨hs.1,hs.2.trans (tr.trans rb)⟩,es⟩
    rw [le_antisymm (tr.trans rs) hs.2] at bad
    linarith

private lemma flow_add (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) (t s : ℝ) (x : R3) :
    Φ (t + s) x = Φ s (Φ t x) := by
  let f : ℝ → R3 := fun u => Φ (t + u) x
  let g : ℝ → R3 := fun u => Φ u (Φ t x)
  have hf : ∀ u : ℝ, HasDerivAt f (abc (f u)) u ∧ f u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    have hder := (hΦ x).2 (t + u)
    have hcomp := hder.comp_const_add t u
    simpa [f] using hcomp
  have hg : ∀ u : ℝ, HasDerivAt g (abc (g u)) u ∧ g u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    simpa [g] using (hΦ (Φ t x)).2 u
  have hv : ∀ u : ℝ, LipschitzOnWith (2 : NNReal) (fun y => abc y) (Set.univ : Set R3) := by
    intro u
    exact abc_lipschitz.lipschitzOnWith
  have hfun : f = g :=
    ODE_solution_unique_univ (v := fun _ y => abc y) (s := fun _ => Set.univ)
      (K := 2) (f := f) (g := g) hv hf hg (t₀ := 0)
      (by simpa [f, g] using (hΦ (Φ t x)).1.symm)
  have := congrFun hfun s
  simpa [f, g] using this


def Across (A : Rect) (γ : ℝ → R3) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) A.region ∧
  A.horizontal (γ a) = -1 ∧ A.horizontal (γ b) = 1

def Carries (Φ : ℝ → R3 → R3) (A B : Rect) (lo hi : ℝ) : Prop :=
  ∀ (γ : ℝ → R3) (a b : ℝ), Across A γ a b →
    ∃ (δ : ℝ → R3) (l u : ℝ), Set.Icc l u ⊆ Set.Icc a b ∧ Across B δ l u ∧
      ∀ t ∈ Set.Icc l u, ∃ s ∈ Set.Icc lo hi, Φ s (γ t) = δ t

variable {Φ : ℝ → R3 → R3} {A B C : Rect} {h a b c d : ℝ}
lemma Link.carry (step : Link Φ A B h) : Carries Φ A B (h-r) (h+r) := by
  obtain ⟨F,cf,edge⟩ := step
  rintro γ l u ⟨lu,cg,mg,gl,gu⟩
  have cv : Continuous B.horizontal := by unfold Rect.horizontal dot; fun_prop
  obtain ⟨j,k,jk,sub,left,right,mid⟩ := cutArc (B.horizontal ∘ F ∘ γ) l u lu
    (cv.comp_continuousOn (cf.comp cg mg)) ((edge _ (mg (Set.left_mem_Icc.mpr lu))).1 gl)
    ((edge _ (mg (Set.right_mem_Icc.mpr lu))).2.1 gu)
  exact ⟨F ∘ γ,j,k,sub,⟨jk,(cf.comp cg mg).mono sub,
    fun t ht => (edge _ (mg (sub ht))).2.2.1 (mid t ht),left,right⟩,
    fun t ht => (edge _ (mg (sub ht))).2.2.2⟩

lemma Carries.compose (hf : IsABCFlow Φ) (first : Carries Φ A B a b)
    (second : Carries Φ B C c d) : Carries Φ A C (a+c) (b+d) := by
  intro γ l u src
  obtain ⟨δ,i,j,ij,p,q⟩ := first γ l u src
  obtain ⟨ζ,k,m,km,s,t⟩ := second δ i j p
  refine ⟨ζ,k,m,km.trans ij,s,?_⟩
  intro x hx
  obtain ⟨t1,ht1,e1⟩ := q x (km hx)
  obtain ⟨t2,ht2,e2⟩ := t x hx
  exact ⟨t1+t2,⟨add_le_add ht1.1 ht2.1,add_le_add ht1.2 ht2.2⟩,
    by rw [flow_add Φ hf,e1,e2]⟩
end
end Step
namespace Step.P0
open OpenProblems.QEDM045
noncomputable section
def T : ℤ := 2473120852079020715041934863620554096996784210205078125000000000000000000000000000000000000000000000
def h : ℝ := (T:ℝ)/D
theorem hlim : h ∈ Set.Icc (0:ℝ) (0.251) := by norm_num [h,T,D,Set.mem_Icc]
def x0 : Triple := ![[23561944901923448369984726014081388711929321289062500000000000000000000000000000000000000000000000000,133720627439650552873938359462944535766795019786529287841023250666390753821561051134793038987021634,-40066979661795379473158532615367149729035655496872076654302983481983143019034152042,2209016324672159094835833191639275876948638847598390669359209771917524732948757909763251903607077,-355126971789924629273583999112753553685656028318001633604440823820656357741588734,12080475204464393458890469197188425914056127714021139131569952150489412005793337781360399670334,-1277563936914611146168602831722497781527204166145133362806106821664355674795845,32110755072585091295433439536591597476203394264416274978718463558391685015290427566590834991,-1889216173132656530544479874111787467421774331748035614869485768665751459703,38821794485649608159932737520852419371032763980413260399493706083023092394955902101923984,8034197283835453856752192361408877111322298763782399813354057635079266427,-130029054678718796125111336659985654825831919215106389498639985202858426108505853534070,89456714715236646809784545812056277349543990593718839718849133061970755,-1187034924242528839416917409885467399922475190155770638654025202452593450537373352584,520273585346216098245050506473281421549488030930388819056760598260280,-6169097439772816377020774078583366073030325331948566296383184809815599313352833378,2042983544741643481888985671711950357852510353766155798518331169542,-20947516527172981437772930880937982342162343095000998245925255922377014179794320,4538798713691308168582816268568964632780905747774706707542302474,-43815235992628753928534438891336736369561657929172521036073158830814407233226,-7654438026048954867545172197962611257546783211176207854145922],[15437582381295800182385846710531041026115417480468750000000000000000000000000000000000000000000000000,-723456384264589698289972490755433893049879980049617119379428856524793568620674435641380378396274055,-14110793774291724079546895989140849101697984977275831345412067138954951009507311760154272392747154,2135884293989360670070825637865694341212179960157217535713278279824010597941619736820177761146160,-154871118032446414886102902729637890127079311416883143782342369131169040917534825892064062415837,-8587292637555969155094850785849818122270613791375755460398165934002124461023523581567201909370,-662301353730111105241149180925262341115948331955069461269446440719963544253779492432723024964,31981329747151565694334761104452151129671764383967349652928429433682821867385455545337025914,-1306159835002564436012526973518262242043999975876310046473856630153275413809528151667289298,-158024088361543936701410174355318765804112860694933133469910506084803472296410715209467404,-389862141826508661162283458140587570245167783987865706787844451934593018015910592554022,656129080938964350949888562245614370680432169842295810176687386799651055288802240630016,11947049367352285648594453724768788859098711335584084585078789202079753336807899742208,-3135642430077055862203834520841235826285324437773880473418547813072078153693298301132,78514969779312139697391435212068210644203399966091617541322819225665630910750426016,15346354009145710847502299575134048728956240801574768417432423269103520396832446595,350501819778755369857525886160057545056506408377705769376577369071935741547971129,-70806548484826564218222042288051249985111288870862656936668835875188378902913142,1021699600451581886735271400737665080709794324558515878248385175477534798634707,366483702089913531252527077920868112775898400623485752176909830455653007749997,1297590908423754151608527558925205631126267784922832594105824086765483534253],[31145545649244765762375664053251966834068298339843750000000000000000000000000000000000000000000000000,723456384264590023626082898946293986194439158859561951659876464362396939850839190723788863068587535,-14110793774291719663950061020080770016437665015135228826592170896990555728855250198964291274255622,-2135884293989354011093623626035878138115870331998628361131542964066150030063217046277018796472201,-154871118032446471681181524836711041015475641540233247120208102178611336706840408946994999777105,8587292637556013033627487402337581905921233047293870306497584848288061960042434061092300607630,-662301353730111126269775221130582348733439177250177119812715576231620478429410815815111495691,-31981329747151447614506403895180997972623925920104061762371471270289603219706921414039827484,-1306159835002566703974552483488033896476255580924894237890687084592973556172239755502314804,158024088361543973653870806242474599029607790901186226671871985622942298131467477661636134,-389862141826505539279054210746777294725626503598573153391978319955275153530124360481564,-656129080938965940437800016187230838418766700223755817809811061879691734438900259084083,11947049367352252478824253912350981813921312662968318929177257606558791994467958529304,3135642430077043439118340391364379061725236051745901003083629595506513443198421578630,78514969779312390290489328092648573916892767928479838574203159517200261532721414090,-15346354009145773093256606595124024239127016913643001185524511532624687383668050879,350501819778754775161023420457888403428375394799032025228162007898835370476768579,70806548484826356671987368735698340808516227104585968416693940205354639262086458,1021699600451589532816722717100024061007883818460366991139237962769983669979536,-366483702089913807084236871432081875214245356140842030272655560927893629778174,1297590908423728443533671857812015923302839936754704100010168788898612771787]]
def s0 : Triple := ![[7071067811865475893475485797625618729397478469379303355911521546221035792595303921228232931686881509,-94554762447096817533041243699237909741616500443328488024999966015674873502550427648878513600774539,-632196108091616502347164958310267691597817814964801249052846285820118210155817300909441689806234,-1559192500919503306491209662096652789670935785311194177290395563502976131545250166705854640951151,-20877881024638721606345932215923012929152786252851709026792001040422319701784830346006242402068,-8402557978638085619818920648071803219118934032817154822982763656026711640693195078057099733372,-286129545075752264778115371537278099933100195262933759181711708463621478223044464303738826160,-19637071098540526250723218241037439398492808972578163789134168471459954487279079481215868763,-2171781876959278947215084805453404584400065348438427752511244131736668002440096198650726423,12435315019945872899360791071788364493466154396289287626074122994213832447400104331426469,-10195124498789668502769127299622196458099783973975497749835233629366075075610511307365427,436966482965687182482449737203234726884719268796185064403100276838452189515475816017377,-27862538121411810860910610484660411036070728969244614480288038118234037695836105615451,2940709905661215581758510560150111644015757332457739713889087012791841855150860284604,2711898725211479093208921099719458422740743957292973597652495771493833323628011810,13352952078908250515411988374423745272954769115606998308287632936015034960062455331,552689724038583595162732885763652197308035103842198953776093203940381248647157376,37468459813264676113725389695103849506921802415579503107016930192165136518731545,3941087635384136419862696783868555933466290031493419195730599151790997482127709,8837856870202925116335622875459327477100184144149291098141745483010506932932,17832259827744218592871611263387809680762012861867611777221353746677088789131],[9996344931487101053810168484899186628900694690292887541300576180200864242614025573096058014393812659,-19558494593532848855454271760451922416959250083908633016548503882896884406444176499594104310780130,-26541374289099245803065047063140857825330355146204463917533101570446469108454750081000944887490599,-945676889547275109835719689334197400605721096181285961607658961010055543777834448403924819265674,152734593884080559097723683260744423171907653732006035799525967392538372444444635951182882690975,-7665432063336988951778819625899035502575824830265679955578897344700616540887035497898145995165,-1191339284591172769446940761271448820927564938595550082154694284396005983603552130751340967801,-22614316136484126080233215436577826101142540250279078389106918102018671172103922189812942557,3578914835084996671176356198362144140253531316356690606986027918816297770196590905286060801,-28199289574555281161366533754251659295757164404080234830281931311984708440952731491932120,-39378574568612627781471760066011517696330157506164351961191872776406195271431825462655936,142724526827501886739638292393858405714979606203022705497870000982484863153458747203587,136963016427344272644835004857904330167094134817786464758888017432612470616991714306248,1503915499467395118157675091526115074103132362337390712336574310630422646048796506026,-928076865372883909916935805947355693435874092547805305450558793897509713910761791874,9322968152590666655992217930870533727822221364029236955404088767461247812591550736,5419865233193965108368020873503574521522664504635493368878953117017157916626555628,36893425060531193699921526808553113168329530474276662714624005267180441882581834,-24214391842518367124987926517121377806635390405346358144298128951395063851600793,96097646571358563880350304958623293306298017020088799464479678961126470164018,167489099939703594757072575991302838457552433423219261780833152907075859334222],[270347943828217915748017161348644688423474574126460803717559707403508679713045829270085128398346343,-723191955999531900065261612054529554119995431943563202518292721822341710873790827524649829366300783,13398150293475284947971938638213034847790566916790798912704545354150799461634856676193646080436343,2793553561782831620055083972858461387263363243571158692249828946565708571987968787385583811147308,122117720150119072716863977361499279077150962034398435680896599050589743230501301656658168480619,-13419354796632528276495838997153679447639971100559629523161698269705825568893344714793160090988,454436517566739099889533528920380156064241135296104135164919593526247820030520755465529259840,87112919316790938322846609802030159764530318424196495374438238268934586554181294491588363212,706387134452257346043450995920994094861830585966321246135576714897630393579771840428648899,-306559896723175216007978178849518188612179372634156409579305904089676808287955936715063782,-2891730099367229248183102924634844841114520198688439249292142068785727136319708757730566,2744408277289978079557764905887851990349479341253214198527875283726875625731901287903678,-31198341969783838069908045575617212977695308603743236094795274357905489938021985401156,-10798158335558365086823044671276806846855115831706434401619394566109625791408450203701,-187084390798779708897511852602115777801428052174888513766915115637705156007814698964,68740350215776307045204139070518814938517565991805123013644399072005510235021786836,-719956286532819041850646946199917672780416838330012572723199299160234191514477386,-389695269594121753809501248853604842975745430846617914123726614639458335700232204,-1683074814480087110917931998243748684039186970939912770255820011115837148064290,1886122053315593826813793740358609489893043948188671155786331796387480464321439,2881070458127687289146245413313975042032205159061731276759592474300674544609]]
def c0 : Triple := ![[-7071067811865474594541401444425847360642812061609725816951094337145029136072254151897446265266682810,-94554762447096834902469319945023031378985238434027636078032463397513949441909645186509110932627207,632196108091673049480664965127477352716936599138251314157023866787377436741121933613853755432621,-1559192500919504350614974266676242123417867060642781813321977374210859094178460417078508119834543,20877881024639214930483555509650973298845973246990323927309649773915220215510610154835679086061,-8402557978638106373559916490166379264299199742143545105600843902335953671270377542767075475996,286129545075753806760512259259831976587118872053570016068306160922012924542321203356955053931,-19637071098540732093231756497564407206434862520524504834383540288734548126963831981791908948,2171781876959277282757104971607510567567145825711917603010912438047187531784002310170957702,12435315019944686908572119465280412603003249672740950723988275640875193915041699267833297,10195124498789611968635945138778223783195165694333038891762837888936109628302036207899162,436966482965683383513249334733523031607219457363527106925546806885733845419500625711753,27862538121411363300026674313098971850782546229664200357138225966397129524392315060995,2940709905661216511478001772206525372796607766565189764852048413094692531907890452872,-2711898725213779931202872798844797485920324512713210079639074365855346363154933188,13352952078908354563225102174576923488123315187395136209045687016665669708768765277,-552689724038590866563762443679365114579495386883660835294712857020169646696535329,37468459813265497976032460997775847291116544219666798813409634300538613953095447,-3941087635384137424883794337301626569833582735425551307451950468317144542208562,8837856870207020473671567297856037580334207932532966179663526526026892624407,-17832259827744049374706866540735662628098691756248443350301910225691577644793],[270347943828217303648425985430698184321960492582296653668159862964314301309842214234506846009242430,723191955999531576045676171147281025515193488331539561957868301078023007286809360236404107946963376,13398150293475291623453751766419412751431410087801307919124456689788095397253858815485963394182060,-2793553561782837363841870476046714003015746803714665475138907378962502756715263579854312269533641,122117720150119038660887994197958193258045442186926987665060083521484526082499580663186608411341,13419354796632497281716044698836425922901145657790665543943804183298201019684187187514000228957,454436517566740334928542896973411950792763079882546861989538395814892907426162753502594563069,-87112919316790999434819250993205829746832718872764107118496906115409559257478967964465820564,706387134452263742630085592506111758500771461852984166747152154239177686114952668125647572,306559896723175540868660869771515331666257464686775481033292443374996118698945963315483657,-2891730099367148821523005302283738707344129149394292179683906856555128289198722456951387,-2744408277289973738966905060029812326447555463999158861434779951705607605517351376627800,-31198341969783753487097280655835245279855728455230274865900650743779441760013280635567,10798158335558394538801457792083472829644170422941003487656182230135666224165006240484,-187084390798778618545237594431947815989977111922241266135030679719315345270735846776,-68740350215776174873188815244107624736247382423830392554369987919553918387399308601,-719956286532827457861886545486438576779907089995402600015922034061862480765206402,389695269594122084154768354438363030726716095319118047875093720376281343023758670,-1683074814480086201228387150614180213807984362156198973116318464555631575192661,-1886122053315594445824225002888891456175549736425993574618786529802938519013603,2881070458127310009712222942654854435483917311231940463544101158500555839149],[-9996344931487101037256131282299715180493343876783801919306668151183267556644773786638598107983873978,-19558494593532901933584826149215549280499926494033144359554214554756443847038172512723578659087655,26541374289099270032136192461942118376873826746552163308876114536616125833529181091969172235449113,-945676889547275235361776877189988733888311882119040122028356797085275580957927032227886591540556,-152734593884080165313319891561608570689034490062308181698528123740830966516584921406979814445339,-7665432063337009195347592646104183470939071379581998024882430519936972916281849415939364079873,1191339284591174569633600454916634784471541821703413019744903274690332049951465779788079142952,-22614316136484258559176892609502406731287499300970849242517796132958022494579263688185043727,-3578914835084993661971533898614317746581457449188562061992590689383172672618367150230539620,-28199289574556593384693604080465841590290745288736657281421776732719638604832259032370332,39378574568612613618020506370502063129870611505005466095854490374943415269393562673457712,142724526827499697223700406959440064856318446940380362839364688424466904225923573148754,-136963016427344478105461472913756153472245012713175478134564137533945753300567106675357,1503915499467381862143510986719576720751911035086157385782648658374419571084487691328,928076865372882435418541241090188059998843548225442917133423430829699665394255714760,9322968152590809178043383835759781302518183472404708520159813810293994921230902585,-5419865233193972103499847905868378580378184982248088837324681731036079270183959694,36893425060531459061053137976410878301127665863254696690832892988439902016585382,24214391842518346938960144792980519381253944322016740636317944804430957734312377,96097646571364738236359855622837490606596377357602508978262649196474240831133,-167489099939703587953908074936392155503662493220567324354912849378471122477347]]
def l0 : Triple := ![[0,23561944901923448369984726014081388711929321289062500000000000000000000000000000000000000000000000000,0,-21801288290835808511326746192436680203560141296329022426658912334081618348995624250500885750805060401,0,6051658805568308809318095370221579548074854141587438716189289087774068180883738514232302692849311573,0,-799921585464216256426829951680925656789686000148728211618549102152189921601498249273643158314103888,0,61678981253312544257692808978121120989075980027470927787329253763746732449437634567420835489265096,0,-3112911536074780314631332451528949747336979412279967066903438759506564131815971267242276739661383,0,110780788689827470451410391797082783434211213826129078504826136598291249038559250624842321973081,0,-2928649713239119712481303728768223297378289874060274767379740325069069259294184604319443387652,0,59775167024656506313497288625105048727427847780251700918460996470491202595986933239823779011,0,-970324426878949524006260912302993759026614054636866352053425354806650843779811402480278476,0,12825961920547753152271144392584636934838448892113321236433311351627505827902762985735847,0,-140721903652814174276224068507021415032337153828473985570881991809680000584907395175008,0,1302065174645144397319628471290222193789676059302607808141536165735658233974278236875,0,-10297170014569631811544255661006398902940712528649867817368110865047922997068854524,0,70401858870924895854144314055749496766467053598301373227492349992554565926642115,0,-420265219450011412356422725014407268503371224576641485426523209516983526671466,0,2209437922323482296377831121387889550320603630594348102980033383245944452677,0,-10307589505193177980630718953000449557313466703491306277056911432159321968,0],[0,15437582381295800182385846710531041026115417480468750000000000000000000000000000000000000000000000000,0,-6131780700402925887143689043531476826878417387487070513066417295733743073873437706289580620911897501,0,730659768398486100638173652786070278585635601078847620134345633847005181420195557799192123954688089,0,-41459540154930896621695573086471117489987344302225558704520719074194824622757414411653925103862250,0,1372304731674391724913942344259064666295413739165464409979878553957588676394678843180341819761480,0,-29731474766345235228894520325344721930728041262786672681151067065221128994287083707103844365895,0,454203451391345644024726208171787352306539532461011097314543075469395715521776091575066183058,0,-5154537596272206523992414069774781934778634186534708045063864721576084533314591496341398239,0,45162646564025052187110291091087759007938860806651864603581838900804749872444525994827644,0,-314710950245377605405780626872778818292848163942309004372257193916283398241364224520437,0,1785751979679099960204065646510402100403965238237396395071979681864340829980191385380,0,-8410643011134766228068651260450333598676963829311124053887264424980628729200213327,0,33406926823036678276802395045654357135054824321102233634677785301410948247317433,0,-113411733843587532413067095560924870348090740279828869566886624757025387022578,0,332859178599170597305816448735133323800640162963654673328529216774300146836,0,-852974729765085580832169944605533933709772123896096377263147990167217034],[0,31145545649244765762375664053251966834068298339843750000000000000000000000000000000000000000000000000,0,-50354302097989119396496527954979643284776617981522375243746023056671339203372180780278751771600998464,0,24422969836494435998705761332829381009432812671973860683955179622470700753571620471149474762731141578,0,-5640804788527429953475989314039793789546138675653480875981300211263668639129586793684678233739243004,0,759977022065169066102010456713310983606145591175485166190385394862245539136696973492996195202060045,0,-67019265531697649403935101382241998715781537400543396473642016723221944246699013137713107889547693,0,4167416945951089919693619875619590403459867870596997918718799720295190575554328180879950955969754,0,-192503906133353678792344515217373592760399154954460963279779379796845377539716715213128183991043,0,6865347583808894176667201129326678837618396796635696022928757233685192102438240396060560192597,0,-194727958818815145143653208175049787517693075820384045935883847781364958272778120094073232105,0,4497497273750911280907996829651746143003156855470707418964357551455390051374275346449247476,0,-86220845947283501507154622004783912894698197099849623403203891357250929419739891239129177,0,1393968361597470213461605164057204665141624119208350719500846228690428517402196687090606,0,-19262280036289344282823718864928483129764243484145780196705886299775853937903523543925,0,230114269746472016105886887614150784277577379854784423701675733274809078245511588234,0,-2400227956659201422775942966806920537152689533777728268194522800534967043477229011,0,22048571603358648864637611610795488558639183575420870728170523798378151991527404,0,-179731991134554402118227501649829792051482222907063008942569377421808757615968,0,1308919833472051954439521772838775920267490145247010286591282156901413815398,0,-8567551672802566380974851638708236328834904363923218599794409700619756359]]
def j0 : Triple := ![[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-27758262378063818951342475500138075467264220171990737121286031002798111444462847430258989334106445313,0,12842018837490553687935176223271490022533527681708540581139670854651746465566356312910559748352712461,0,-2376480855700672643610194120627749984974793274342600492390311051053096611156756469104438441230543859,0,235596354032088902816124783298686839324831311055387764144414885169424492106190239921076052503824216,0,-14532767578973194462325718527305898662432336616168032271930900226034284493797791394296936685058985,0,611218750812965505607648373865207245226971581731122948668862251267567228014188500084298318465025,0,-18644363137866708405097005701605456634932619797581619267528999681768386884399834148059903825974,0,431279269877337785669839630088299345093810539590330751657570554537481954458370032833044629084,0,-7824551066323488837579253015018309679722797108443448182814043474213014375411152213000419259,0,114313653415561282958767128991681779166628602948706974791005578000573419564353483660553993,0,-1373657309482338241555353435382519943414130197171000569752324691424655983211234178604379,0,13815340584839115085156424863608040418152526677258185998785600925123764102012153759219,0,-117996876552700863384514901243491826568684599239905373398885294448826054004797600970,0,866504830460814060131687469734845401015085422719264572040003587430377548987360393,0,-5529349065699076496142539929173000811913770412757133560651736177850205229766942,0,30944581077737298917580028220099104246760674657505500290139863140360743823595,0,-153113689970606204746045494634190725403024204635472003869664408013273245438,0,674630155536127887965971538786081066644106435726113554433375839373700323],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-11915947488964725426444008259621055618762115186313200634776504789613671420056562055833637714385986329,0,2366496742662745753143685218936551877593524175720042320523458636028520405636987448980009570131240300,0,-187993672789168981783992252391930338693777461666430675598412762601521423582181607162544460845595604,0,8000438332904836993738523700405434274767015475855491675774479736940076114870805377243810903397079,0,-211850673474654503113419205785151582228717429850375151787606823825107403687202023243371148003842,0,3824850758523932256594730573961323653377340364664691177426860721922828081855012007767993792347,0,-50084308562305577955993231014145287015966107756105965102759696747164280171472328727834379903,0,497334992374616374224191048802377698555702340953241429294802673628297728148078902381748590,0,-3873344871608235850983363826425941475899835232844479238468779510458564392021657931995844,0,24291881103544502521928275931101882873851387347133571056803138543202438743194206000203,0,-125307696812991678822132043573383582331280310894240023922409238793759855503092190218,0,540999976516928015315259788220203800210360122720292405802720379852637701271359504,0,-1983546865140573478961288380099880355301712251532654729758510347136872645889704,0,6252867800771341113453068945221655086028412717896878643758647516273366835856,0,-17128469969983826933066519548927158046131997827862136059230962066361090005,0],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-48502250689459477882591348659646316994982898230794673404217835950558157520617896807380020618438720704,0,39207805365719539960270068719835503985268478682612197455718083412580529037949706477066480427289358624,0,-12677778698877757156061776706469134012859890729667118846957072298556442602945100038110455039758892146,0,2196074287994494212363907303084851088877121422166763895231886686764810015088613060486246437876801462,0,-236698990331078197563766331388504135507242198451457043151122909839706968856223562527162062583499824,0,17394596616636211813316511496496929674658372901476910786672544896691252458069247243272774726921058,0,-927117676639684841435959728647106442701067423113530447769316362778736575821479609861646025425018,0,37472744975839352810212955468046797734197769591091556881091683864282148300215763888968679217229,0,-1187916647608067605038463836668638804081992268566670765139227081949691194650883761716924189435,0,30324542652878309802301779305354490971566888191178857819604548482118357113489724951859207144,0,-636713666577104045926641772183084164358613351177024177099177087617214826594543104471017480,0,11189147055698411895110858792879725179373842246457056494826720617898692341865424650124891,0,-166984250922065164711692915710964397696256380765611358504052441792332292597635992771142,0,2142622222067092484254068563309804019177590645501674114616715937945985820048083714545,0,-23890114976437893096649925683116585836208331515400419076221709119016203934381077181,0,233613779352258265858252974203718609312652331248460788823358166423222254544497845,0,-2019749392273672515795068386741002050570148198420313339036702473949268715253120,0,15549585929196999084112506246265478460516622343459279448537857163992111273067,0,-107281637959488555456905809521146008046152767903538473724407728360514143793,0]]
theorem ok0 : certify T x0 s0 c0 l0 j0 := by decide +kernel
def ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
def inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
def inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
def p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
def src : Rect := ⟨p0,inA,inB,ix⟩
lemma start0 : curve x0 0 = p0 := by
  funext k; fin_cases k <;> norm_num [curve,startVal,x0,D,p0]
end
end Step.P0
namespace Step.P127
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(2652839157010665/1125899906842624)+(4)*Real.pi,(3476234512995255/2251799813685248)+(-4)*Real.pi,(7013353389009475/2251799813685248)+(4)*Real.pi]
def mx : R3 := ![(18592358998672194186536725601781620750306770944000000000/472743923897766407709217346316139545827191290989),(-45734654441806367479821699642177228381632856064000000000/1418231771693299223127652038948418637481573872967),(-56044254156292002605652968852698406222318010368000000000/1418231771693299223127652038948418637481573872967)]
def b0 : R3 := ![(3518400145354931/281474976710656000000000),(-6543738066638963/1125899906842624000000000),(-4572521526693703/562949953421312000000000)]
def b1 : R3 := ![(-3518400145354931/1801439850948198400000000),(-4572521526693703/3602879701896396800000000),(-6543738066638963/7205759403792793600000000)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P127
namespace Step.P128
open OpenProblems.QEDM045
noncomputable section
def ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
def inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
def inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
def p0 : R3 := ![(530567829964630807812771906123/225179981368524800000000000000),(1390493807871657430672481196021/900719925474099200000000000000),(1402670679670076402596666153601/450359962737049600000000000000)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P128
namespace Step.P1087
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(530567832839635192187228093877/225179981368524800000000000000)+(26)*Real.pi,(695246904467232402596666153601/450359962737049600000000000000)+(-30)*Real.pi,(2805341358277345430672481196021/900719925474099200000000000000)+(30)*Real.pi]
def mx : R3 := ![(10334417347979062815674137399064837398070307010755242971888724793093117834936792313021089999939394370845647520285420709346155272601600000000/262771013095375420264004896497975438847812801873133065151773210401484619206994573563603488538618910623328770266098563593124500620637),(-8473749985436621606365491287141553469182845475962485449404966668591685247173270897892818628785869449041922937290756296436389563596800000000/262771013095375420264004896497975438847812801873133065151773210401484619206994573563603488538618910623328770266098563593124500620637),(-10383920148502238453699480316861758960198875337592098053464859104234848407159328894698000051552129139162719700364665416223886095155200000000/262771013095375420264004896497975438847812801873133065151773210401484619206994573563603488538618910623328770266098563593124500620637)]
def b0 : R3 := ![(3518400145354931/281474976710656000000000),(-6543738066638963/1125899906842624000000000),(-4572521526693703/562949953421312000000000)]
def b1 : R3 := ![(-3518400145354931/1801439850948198400000000),(-4572521526693703/3602879701896396800000000),(-6543738066638963/7205759403792793600000000)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P1087

namespace SectionABC
open Step OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def src (i : Bool) := if i then P128.src else P0.src
def dst (i : Bool) := if i then P1087.dest else P127.dest
def wind (i : Bool) : Fin 3 → ℤ := if i then ![13,-15,15] else ![2,-2,2]
def offset (i : Bool) : ℝ := if i then -408567/800000 else 0
def pt (u v : ℝ) := P0.p0 + u • P127.b0 + v • P0.inB
def base : Set R3 := {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = pt u v}
def horiz (x : R3) := dot P127.mx (x-P0.p0)
def normal : R3 := ![(3905078722999100310000370712576/30132610065820832926145872367981),(-63381862334243064857856630063104/90397830197462498778437617103943),(63381862334243064857856630063104/90397830197462498778437617103943)]

lemma axes (u v : ℝ) : horiz (pt u v) = u ∧ dot normal (pt u v-P0.p0) = 0 := by
  constructor <;> norm_num [horiz,pt,dot,P127.mx,P127.b0,P0.p0,P0.inB,normal,Matrix.cons_val_two] <;> ring

lemma strip (i : Bool) (u v : ℝ) :
    (src i).p + u • (src i).a + v • (src i).b = pt (offset i + 0.15625*u) v := by
  cases i <;> funext k <;> fin_cases k <;>
    norm_num [src,offset,pt,P0.src,P128.src,P0.p0,P128.p0,P127.b0,P0.inB,P128.inB,P0.inA,P128.inA] <;> ring

lemma coordIn (i : Bool) (u v : ℝ) :
    (src i).horizontal (pt u v) = (u-offset i)/0.15625 := by
  cases i <;> norm_num [src,offset,pt,Rect.horizontal,dot,P0.src,P128.src,P0.p0,P128.p0,
    P0.ix,P128.ix,P127.b0,P0.inB,Matrix.cons_val_two] <;> ring

lemma onBase (i : Bool) (x : R3) (hx : x ∈ (src i).region) :
    x ∈ base ∧ |horiz x - offset i| ≤ 0.15625 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  rw [strip,(axes _ _).1]
  rw [abs_le] at hu
  refine ⟨⟨_,_,?_,hv,rfl⟩,?_⟩
  · rw [abs_le]; cases i <;> constructor <;> norm_num [offset] <;> linarith
  · rw [abs_le]; constructor <;> linarith

lemma entrance (i : Bool) (x : R3) (hx : x ∈ base) :
    (horiz x = -1 → (src i).horizontal x ≤ -1) ∧
    (horiz x = 1 → 1 ≤ (src i).horizontal x) ∧
    (|(src i).horizontal x| ≤ 1 → x ∈ (src i).region) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  rw [(axes _ _).1,coordIn]
  refine ⟨?_,?_,fun h => ⟨_,_,h,hv,?_⟩⟩
  · intro h; cases i <;> norm_num [offset] <;> linarith
  · intro h; cases i <;> norm_num [offset] <;> linarith
  · rw [strip]; congr 1; ring

lemma exitPlane (i : Bool) (x : R3) (hx : x ∈ (dst i).region) :
    let y : R3 := fun k => x k - (wind i k : ℝ) * (2*Real.pi)
    y ∈ base ∧ horiz y = (dst i).horizontal x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  let y : R3 := fun k => ((dst i).p + u • (dst i).a + v • (dst i).b) k - (wind i k : ℝ)*(2*Real.pi)
  have eq : y = pt u (offset i + 0.15625*v) := by
    cases i <;> funext k <;> fin_cases k <;>
      norm_num [y,dst,wind,offset,pt,P127.dest,P1087.dest,P127.dst,P1087.dst,P127.b0,P1087.b0,
        P127.b1,P1087.b1,P0.p0,P0.inB] <;> ring
  have h : (dst i).horizontal ((dst i).p + u • (dst i).a + v • (dst i).b) = u := by
    cases i <;> norm_num [dst,Rect.horizontal,dot,P127.dest,P1087.dest,P127.mx,P1087.mx,P127.dst,P1087.dst,
      P127.b0,P1087.b0,P127.b1,P1087.b1,Matrix.cons_val_two] <;> ring
  refine ⟨⟨_,_,hu,?_,eq⟩,Eq.trans (congrArg horiz eq) ((axes _ _).1.trans h.symm)⟩
  rw [abs_le] at hv
  rw [abs_le]; cases i <;> constructor <;> norm_num [offset] <;> linarith

lemma compact (i : Bool) : IsCompact (src i).region := by
  let f := fun z : ℝ × ℝ => (src i).p + z.1 • (src i).a + z.2 • (src i).b
  have eq : (src i).region = f '' (Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1) := by
    ext x
    simp only [Rect.region,box,Set.mem_ofPred_eq,Set.mem_image,Prod.exists,Set.mem_prod,
      Set.mem_Icc,abs_le,f]
    aesop
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).image (by unfold f; fun_prop)

lemma near (x : R3) (hx : x ∈ base) : ‖x-P0.p0‖ ≤ 0.001 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  have small : ‖P127.b0‖ ≤ (0.0005:ℝ) ∧ ‖P0.inB‖ ≤ (0.0005:ℝ) := by
    constructor <;> rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0005)] <;>
      intro i <;> fin_cases i <;> norm_num [Real.norm_eq_abs,P127.b0,P0.inB]
  rw [show pt u v-P0.p0 = u • P127.b0 + v • P0.inB by unfold pt; abel]
  exact (norm_add_le _ _).trans (by linarith [scale_le hu P127.b0,scale_le hv P0.inB,small.1,small.2])

lemma inBox (x : R3) (hx : x ∈ base) : InBox x := by
  intro i
  have h := (coord (x-P0.p0) i).trans (near x hx)
  rw [Pi.sub_apply,abs_le] at h
  fin_cases i <;> norm_num [P0.p0] at h ⊢ <;> constructor <;> linarith [Real.pi_gt_three]
end
end SectionABC
namespace SectionABC
open Step OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def field0 : R3 := fun i => val (P0.s0 (i-1)) 0 + val (P0.c0 (i+1)) 0

lemma normalBound : size normal ≤ 2 := by norm_num [size,normal,Matrix.cons_val_two]

lemma projection : 0.4 ≤ dot normal (abc P0.p0) := by
  have A : 0.41 ≤ dot normal field0 := by
    change 0.41 ≤ normal 0 * (val (P0.s0 2) 0 + val (P0.c0 1) 0) +
      normal 1 * (val (P0.s0 0) 0 + val (P0.c0 2) 0) +
      normal 2 * (val (P0.s0 1) 0 + val (P0.c0 0) 0)
    norm_num [normal,startVal,P0.s0,P0.c0,D,Matrix.cons_val_two]
  have E : ‖abc P0.p0 - field0‖ ≤ 16*e := by
    rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 16*e)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,← P0.start0]
    have eq : abc (curve P0.x0 0) i =
        Real.sin (val (P0.x0 (i-1)) 0) + Real.cos (val (P0.x0 (i+1)) 0) := by fin_cases i <;> rfl
    rw [eq,abs_le]
    have H := Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    have S := abs_le.mp (trig _ _ _ _ _ (P0.ok0 (i-1)).1 0 H).1
    have C := abs_le.mp (trig _ _ _ _ _ (P0.ok0 (i+1)).1 0 H).2
    unfold field0
    constructor <;> linarith
  have B := (dbound normal _).trans (mul_le_mul normalBound E (norm_nonneg _) (by norm_num))
  rw [dsub,abs_le] at B
  unfold e at B
  linarith

lemma localCircle (a b : ℝ) (h : |a-b| ≤ 1) (hz : circDist a b ≤ 0) : a = b := by
  unfold circDist at hz
  have E := abs_nonpos_iff.mp hz
  let n := round ((a-b)/(2*Real.pi))
  change a-b-2*Real.pi*(n:ℝ) = 0 at E
  rw [abs_le] at h
  have N : n = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · have p : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left p Real.pi_pos.le, Real.pi_gt_three]
    · have p : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [mul_le_mul_of_nonneg_left p Real.pi_pos.le, Real.pi_gt_three]
  rw [N] at E
  simpa [sub_eq_zero] using E

lemma separate (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ)
    (i j : Bool) (x : R3) (hx : x ∈ (src i).region) (y : R3) (hy : y ∈ (src j).region)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/100)) (same : torusDist (Φ t x) y = 0) :
    i = j ∧ t = 0 := by
  obtain ⟨bx,ox⟩ := onBase i x hx
  obtain ⟨by',oy⟩ := onBase j y hy
  have range (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) t) : ‖Φ s x - P0.p0‖ ≤ 0.021 := by
    have H := move hf x 0 s
    rw [(hf x).1,sub_zero,abs_of_nonneg hs.1] at H
    have G := dist_triangle (Φ s x) x P0.p0
    simp only [dist_eq_norm] at G
    linarith [near x bx,hs.2,ht.2]
  have eq : Φ t x = y := by
    have G := dist_triangle (Φ t x) P0.p0 y
    simp only [dist_eq_norm] at G
    rw [norm_sub_rev P0.p0 y] at G
    have sm : ‖Φ t x - y‖ ≤ 1 := by linarith [range t ⟨ht.1,le_rfl⟩,near y by']
    funext k
    apply localCircle _ _ ((coord (Φ t x - y) k).trans sm)
    have Z := same.le
    unfold torusDist at Z
    rw [max_le_iff,max_le_iff] at Z
    fin_cases k
    · exact Z.1
    · exact Z.2.1
    · exact Z.2.2
  have plane (z : R3) (hz : z ∈ base) : dot normal (z-P0.p0) = 0 := by
    obtain ⟨u,v,_,_,rfl⟩ := hz
    exact (axes u v).2
  have zero : t = 0 := by
    by_contra ne
    have pos := lt_of_le_of_ne ht.1 (Ne.symm ne)
    let f := fun s => dot normal (Φ s x - P0.p0)
    have dv (s : ℝ) : HasDerivAt f (dot normal (abc (Φ s x))) s := by
      have c (k : Fin 3) := ((hasDerivAt_pi.mp ((hf x).2 s) k).sub_const (P0.p0 k)).const_mul (normal k)
      exact ((c 0).add (c 1)).add (c 2)
    obtain ⟨s,hs,H⟩ := exists_hasDerivAt_eq_slope _ _ pos
      (fun u _ => (dv u).continuousAt.continuousWithinAt) (fun u _ => dv u)
    unfold f at H
    rw [eq,(hf x).1,plane x bx,plane y by',sub_zero,zero_div] at H
    have A := (lip (Φ s x) P0.p0).trans (mul_le_mul_of_nonneg_left
      (range s ⟨hs.1.le,hs.2.le⟩) (by norm_num))
    have B := (dbound normal _).trans (mul_le_mul normalBound A (norm_nonneg _) (by norm_num))
    rw [dsub,abs_le] at B
    linarith [projection]
  rw [zero,(hf x).1] at eq
  rw [eq,abs_le] at ox
  rw [abs_le] at oy
  refine ⟨?_,zero⟩
  cases i <;> cases j <;> first | rfl | norm_num [offset] at ox oy; linarith
end
end SectionABC
set_option autoImplicit false

namespace ABCCertificate
open OpenProblems.QEDM045

private lemma abc_lipschitz : LipschitzWith 2 abc := by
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

private lemma flow_add (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) (t s : ℝ) (x : R3) :
    Φ (t + s) x = Φ s (Φ t x) := by
  let f : ℝ → R3 := fun u => Φ (t + u) x
  let g : ℝ → R3 := fun u => Φ u (Φ t x)
  have hf : ∀ u : ℝ, HasDerivAt f (abc (f u)) u ∧ f u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    have hder := (hΦ x).2 (t + u)
    have hcomp := hder.comp_const_add t u
    simpa [f] using hcomp
  have hg : ∀ u : ℝ, HasDerivAt g (abc (g u)) u ∧ g u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    simpa [g] using (hΦ (Φ t x)).2 u
  have hv : ∀ u : ℝ, LipschitzOnWith (2 : NNReal) (fun y => abc y) (Set.univ : Set R3) := by
    intro u
    exact abc_lipschitz.lipschitzOnWith
  have hfun : f = g :=
    ODE_solution_unique_univ (v := fun _ y => abc y) (s := fun _ => Set.univ)
      (K := 2) (f := f) (g := g) hv hf hg (t₀ := 0)
      (by simpa [f, g] using (hΦ (Φ t x)).1.symm)
  have := congrFun hfun s
  simpa [f, g] using this


private lemma bound (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ) (ht : 0 ≤ t) (x y : R3) :
    dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (2*t) := by
  have ct (z : R3) : Continuous (fun a => Φ a z) :=
    continuous_iff_continuousAt.mpr fun a => ((h z).2 a).continuousAt
  have H := dist_le_of_trajectories_ODE (v := fun _ => abc) (K := 2)
    (f := fun a => Φ a x) (g := fun a => Φ a y) (a := 0) (b := t) (δ := dist x y)
    (fun _ => abc_lipschitz) (ct x).continuousOn (fun a _ => ((h x).2 a).hasDerivWithinAt)
    (ct y).continuousOn (fun a _ => ((h y).2 a).hasDerivWithinAt)
    (by rw [(h x).1,(h y).1]) t ⟨ht,le_rfl⟩
  simpa using H

private noncomputable def shift (m : Fin 3 → ℤ) : R3 := fun k => (m k : ℝ)*(2*Real.pi)

private lemma shiftFlow (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ)
    (x : R3) (m : Fin 3 → ℤ) : Φ t (x + shift m) = Φ t x + shift m := by
  have periodic (v : R3) : abc (v + shift m) = abc v := by
    simp [abc,shift,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  have eq : (fun a => Φ a (x + shift m)) = fun a => Φ a x + shift m := by
    apply ODE_solution_unique_univ (v := fun _ => abc) (s := fun _ => Set.univ)
      (K := 2) (t₀ := 0) (fun _ => abc_lipschitz.lipschitzOnWith)
    · exact fun a => ⟨(h _).2 a,trivial⟩
    · intro a
      refine ⟨?_,trivial⟩
      rw [periodic]
      exact ((h x).2 a).add_const _
    · rw [(h _).1,(h x).1]
  exact congrFun eq t

private lemma circle (a b : ℝ) :
    circDist a b = ‖((a-b : ℝ) : AddCircle (2*Real.pi))‖ := by
  rw [AddCircle.norm_eq,circDist,div_eq_inv_mul,mul_comm (2*Real.pi) (↑(round _))]
private lemma circleShift (a b : ℝ) (i j : ℤ) :
    circDist (a+i*(2*Real.pi)) (b+j*(2*Real.pi)) = circDist a b := by
  rw [circle,circle]
  simp only [AddCircle.coe_sub,AddCircle.coe_add,← zsmul_eq_mul,
    AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]

private lemma invariant (x y : R3) (i j : Fin 3 → ℤ) :
    torusDist (x + shift i) (y + shift j) = torusDist x y := by
  simp only [torusDist,Pi.add_apply,shift,circleShift]

private lemma sym (x y : R3) : torusDist x y = torusDist y x := by
  have eq (a b : ℝ) : circDist a b = circDist b a := by
    rw [circle,circle,← neg_sub b a,AddCircle.coe_neg,norm_neg]
  unfold torusDist
  rw [eq (x 0),eq (x 1),eq (x 2)]

private lemma small (x y : R3) : torusDist x y ≤ dist x y := by
  have coord (k : Fin 3) : circDist (x k) (y k) ≤ dist x y := by
    apply le_trans _ (dist_le_pi_dist x y k)
    rw [Real.dist_eq,circle,AddCircle.norm_eq' _ (by positivity)]
    have hb := round_le ((2*Real.pi)⁻¹*(x k-y k)) 0
    simp only [Int.cast_zero,sub_zero] at hb
    apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [abs_mul,abs_inv,abs_of_pos (by positivity : 0 < 2*Real.pi),
      ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact max_le (coord 0) (max_le (coord 1) (coord 2))

private lemma transport (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ) (ht : 0 ≤ t)
    (x y : R3) : torusDist (Φ t x) (Φ t y) ≤ torusDist x y * Real.exp (2*t) := by
  let m : Fin 3 → ℤ := fun k => round ((x k-y k)/(2*Real.pi))
  have hxy : dist x (y+shift m) ≤ torusDist x y := by
    rw [dist_pi_le_iff (by unfold torusDist circDist; positivity : 0 ≤ torusDist x y)]
    intro k
    rw [Real.dist_eq,Pi.add_apply,shift,← sub_sub,mul_comm (m k : ℝ)]
    change circDist (x k) (y k) ≤ _
    unfold torusDist
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have H := (small _ _).trans ((bound Φ h t ht x (y+shift m)).trans
    (mul_le_mul_of_nonneg_right hxy (Real.exp_pos _).le))
  rw [shiftFlow Φ h] at H
  have hz : shift 0 = 0 := by ext; simp [shift]
  simpa only [hz,add_zero] using (invariant (Φ t x) (Φ t y) 0 m).symm.le.trans
    (by simpa only [hz,add_zero] using H : torusDist (Φ t x + shift 0) (Φ t y + shift m) ≤ _)

private abbrev Trip := R3 × R3 × ℝ

private lemma contGap (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ)
    (K : Set Trip) (pos : ∀ p ∈ K, 0 ≤ p.2.2) :
    ContinuousOn (fun p : Trip => torusDist (Φ p.2.2 p.1) p.2.1) K := by
  have cf : ContinuousOn (fun p : Trip => Φ p.2.2 p.1) K := by
    intro q hq
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    let G : Trip → ℝ := fun p => dist p.1 q.1 * Real.exp (2*p.2.2) +
      dist (Φ p.2.2 q.1) (Φ q.2.2 q.1)
    have ht : Continuous (fun a => Φ a q.1) :=
      continuous_iff_continuousAt.mpr fun a => ((h _).2 a).continuousAt
    have cg : Continuous G := by
      unfold G
      exact (by fun_prop : Continuous (fun p : Trip => dist p.1 q.1 * Real.exp (2*p.2.2))).add
        ((ht.comp continuous_snd.snd).dist continuous_const)
    have g0 : G q = 0 := by simp [G]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _
      (g0 ▸ cg.continuousWithinAt (x := q) (s := K) : Filter.Tendsto G (nhdsWithin q K) (nhds 0))
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (dist_triangle _ (Φ p.2.2 q.1) _).trans (add_le_add (bound Φ h _ (pos p hp) p.1 q.1) le_rfl)
  have cc (k : Fin 3) : ContinuousOn (fun p : Trip =>
      circDist (Φ p.2.2 p.1 k) (p.2.1 k)) K := by
    simp_rw [circle]
    have h1 := (continuous_apply k).comp_continuousOn cf
    have h2 : Continuous (fun p : Trip => p.2.1 k) := by fun_prop
    exact ((AddCircle.continuous_mk' (2*Real.pi)).comp_continuousOn
      (h1.sub h2.continuousOn)).norm
  exact (cc 0).sup ((cc 1).sup (cc 2))

private lemma clearance (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (S : Bool → Set R3)
    (D δ : ℝ) (hd : 0 < δ) (hc : ∀ i, IsCompact (S i))
    (noRet : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
      torusDist (Φ t x) y = 0 → i = j ∧ t = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
      torusDist (Φ t x) y < η → i = j ∧ t ≤ δ := by
  have each (i j : Bool) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ S i, ∀ y ∈ S j,
      ∀ t ∈ Set.Icc (0 : ℝ) D, torusDist (Φ t x) y < η → i = j ∧ t ≤ δ := by
    let a := if i = j then δ else 0
    have ha : 0 ≤ a := by unfold a; split <;> linarith
    let K : Set Trip := S i ×ˢ (S j ×ˢ Set.Icc a D)
    have ck : IsCompact K := (hc i).prod ((hc j).prod isCompact_Icc)
    obtain ⟨η,hη,lower⟩ := ck.exists_forall_le' (contGap Φ h K
      (fun p hp => ha.trans hp.2.2.1)) (a := (0 : ℝ)) (by
        rintro ⟨x,y,t⟩ ⟨hx,hy,ht,tu⟩
        change 0 < torusDist (Φ t x) y
        have hn : 0 ≤ torusDist (Φ t x) y := by unfold torusDist circDist; positivity
        refine lt_of_le_of_ne hn (fun eq => ?_)
        obtain ⟨same,t0⟩ := noRet i j x hx y hy t ⟨ha.trans ht,tu⟩ eq.symm
        change a ≤ t at ht
        simp [a,same,t0,hd.not_ge] at ht)
    refine ⟨η,hη,?_⟩
    intro x hx y hy t ht near
    have lt : t < a := by
      by_contra! hta
      exact (not_lt_of_ge (lower (x,y,t) ⟨hx,hy,hta,ht.2⟩)) near
    by_cases same : i = j
    · exact ⟨same,by simpa [a,same] using lt.le⟩
    · simp [a,same] at lt
      exact (not_lt_of_ge ht.1 lt).elim
  choose r hr run using each
  refine ⟨min (min (r false false) (r false true)) (min (r true false) (r true true)),
    by simp only [lt_min_iff,hr,and_self],?_⟩
  intro i j x hx y hy t ht near
  apply run i j x hx y hy t ht
  simp only [lt_min_iff] at near
  cases i <;> cases j <;> tauto

private lemma cutArc (g : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (cg : ContinuousOn g (Set.Icc a b)) (left : g a ≤ -1) (right : 1 ≤ g b) :
    ∃ l r, l ≤ r ∧ Set.Icc l r ⊆ Set.Icc a b ∧ g l = -1 ∧ g r = 1 ∧
      ∀ t ∈ Set.Icc l r, |g t| ≤ 1 := by
  have level (c : ℝ) : IsCompact (Set.Icc a b ∩ g ⁻¹' {c}) :=
    isCompact_Icc.inter_right (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      |>.of_isClosed_subset (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        (fun x hx => ⟨hx.1,hx⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc ab cg (show (1:ℝ) ∈ Set.Icc (g a) (g b) from ⟨by linarith,right⟩)
  obtain ⟨r,hr,first⟩ := (level 1).exists_isLeast ⟨v,hv,ev⟩
  have er : g r = 1 := hr.2
  have ar := hr.1.1
  have rb := hr.1.2
  have ca := cg.mono (Set.Icc_subset_Icc le_rfl rb)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ar ca (show (-1:ℝ) ∈ Set.Icc (g a) (g r) from ⟨left,by linarith⟩)
  obtain ⟨l,hl,last⟩ := ((level (-1)).inter_right (isClosed_Iic (a := r))).exists_isGreatest
    ⟨w,⟨⟨hw.1,hw.2.trans rb⟩,ew⟩,hw.2⟩
  have lr : l ≤ r := hl.2
  have el : g l = -1 := hl.1.2
  have al := hl.1.1.1
  refine ⟨l,r,lr,Set.Icc_subset_Icc al rb,el,er,?_⟩
  rintro t ⟨lt,tr⟩
  rw [abs_le]
  constructor
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc tr
      (cg.mono (Set.Icc_subset_Icc (al.trans lt) rb))
      (show (-1:ℝ) ∈ Set.Icc (g t) (g r) from ⟨bad.le,by linarith⟩)
    have sl : s ≤ l := last ⟨⟨⟨al.trans (lt.trans hs.1),hs.2.trans rb⟩,es⟩,hs.2⟩
    rw [le_antisymm hs.1 (sl.trans lt)] at bad
    linarith
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc (al.trans lt)
      (cg.mono (Set.Icc_subset_Icc le_rfl (tr.trans rb)))
      (show (1:ℝ) ∈ Set.Icc (g a) (g t) from ⟨by linarith,bad.le⟩)
    have rs : r ≤ s := first ⟨⟨hs.1,hs.2.trans (tr.trans rb)⟩,es⟩
    rw [le_antisymm (tr.trans rs) hs.2] at bad
    linarith

private def Cross (S : Set R3) (u : R3 → ℝ) (A : Set R3) :=
  ∃ (a b : ℝ) (γ : ℝ → R3), a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧
    Set.MapsTo γ (Set.Icc a b) S ∧ u (γ a) = -1 ∧ u (γ b) = 1 ∧ A = γ '' Set.Icc a b

private lemma pushArc {S U A : Set R3} {u v : R3 → ℝ}
    (path : Cross S u A) (F : R3 → R3) (cf : ContinuousOn F S) (cv : Continuous v)
    (edge : ∀ x ∈ S, (u x = -1 → v (F x) ≤ -1) ∧ (u x = 1 → 1 ≤ v (F x)) ∧
      (|v (F x)| ≤ 1 → F x ∈ U)) :
    ∃ B, Cross U v B ∧ ∀ y ∈ B, ∃ x ∈ A, x ∈ S ∧ F x = y := by
  obtain ⟨a,b,g,ab,cg,mg,ga,gb,rfl⟩ := path
  have c := cf.comp cg mg
  obtain ⟨l,r,lr,sub,el,er,mid⟩ := cutArc (v ∘ F ∘ g) a b ab
    (cv.comp_continuousOn c) ((edge _ (mg (Set.left_mem_Icc.mpr ab))).1 ga)
      ((edge _ (mg (Set.right_mem_Icc.mpr ab))).2.1 gb)
  refine ⟨_,⟨l,r,F ∘ g,lr,c.mono sub,?_,el,er,rfl⟩,?_⟩
  · exact fun t ht => (edge _ (mg (sub ht))).2.2 (mid t ht)
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨g t,⟨t,sub ht,rfl⟩,mg (sub ht),rfl⟩


open Step SectionABC
noncomputable section
set_option maxHeartbeats 5000000
def low (i : Bool) : ℝ := if i then 238.168338 else 31.655934
def Returns : Prop := ∀ (Φ : ℝ → R3 → R3), IsABCFlow Φ →
    ∀ i, Carries Φ (src i) (dst i) (low i) (low i + 1/500)

private theorem mkCompact (cert : Returns) (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (T : ℕ) (D W : ℝ) (L : Bool → ℝ) (S : Bool → Set R3) (P : Set (Set R3)),
      1 ≤ T ∧ 0 ≤ W ∧ W < D ∧
      (∀ i, 0 < L i ∧ L i + W ≤ (T : ℝ)) ∧
      (∃ A ∈ P, ∀ x ∈ A, InBox x) ∧
      (∀ A ∈ P, Set.Nonempty A) ∧
      (∀ A ∈ P, ∀ i, ∃ B ∈ P, ∀ y ∈ B, ∃ x ∈ A,
        (∃ p ∈ S i, ∃ m : Fin 3 → ℤ, ∀ k, x k = p k + (m k : ℝ) * (2 * Real.pi)) ∧
        ∃ t ∈ Set.Icc (L i) (L i + W), Φ t x = y) ∧
      (∀ i, IsCompact (S i)) ∧
      (∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
        torusDist (Φ t x) y = 0 → i = j ∧ t = 0) := by

  let P : Set (Set R3) := {A | ∃ C, Cross base horiz C ∧ ∃ d : Fin 3 → ℤ,
      A = (fun x => x + shift d) '' C}
  refine ⟨239,1/100,1/500,low,fun i => (src i).region,P,by decide,by norm_num,
    by norm_num,?_,?_,?_,?_,compact,separate Φ hΦ⟩
  · intro i; cases i <;> norm_num [low]
  · let γ := fun t => pt t 0
    have path : Cross base horiz (γ '' Set.Icc (-1) 1) := by
      refine ⟨-1,1,γ,by norm_num,?_,?_,(axes _ _).1,(axes _ _).1,rfl⟩
      · unfold γ pt; fun_prop
      · exact fun t ht => ⟨t,0,abs_le.mpr ht,by norm_num,rfl⟩
    refine ⟨γ '' Set.Icc (-1) 1,⟨_,path,0,?_⟩,?_⟩
    · have hz : shift 0 = 0 := by ext; simp [shift]
      simp [hz]
    · rintro _ ⟨t,ht,rfl⟩
      exact inBox _ ⟨t,0,abs_le.mpr ht,by norm_num,rfl⟩
  · rintro _ ⟨_,⟨a,b,g,ab,_,_,_,_,rfl⟩,d,rfl⟩
    exact ⟨_,⟨g a,⟨a,Set.left_mem_Icc.mpr ab,rfl⟩,rfl⟩⟩
  rintro _ ⟨C,path,d,rfl⟩ i
  obtain ⟨_,⟨a,b,g,ab,cg,mg,ga,gb,rfl⟩,back⟩ :=
    pushArc (U := (src i).region) (v := (src i).horizontal) path id
      continuous_id.continuousOn (by unfold Rect.horizontal dot; fun_prop) (entrance i)
  obtain ⟨δ,l,w,sub,⟨lw,cd,md,dl,dw⟩,go⟩ :=
    cert Φ hΦ i g a b ⟨ab,cg,mg,ga,gb⟩
  let f : ℝ → R3 := fun t => δ t - shift (wind i)
  have path' : Cross base horiz (f '' Set.Icc l w) := by
    refine ⟨l,w,f,lw,cd.sub continuousOn_const,fun t ht => (exitPlane i _ (md ht)).1,?_,?_,rfl⟩
    · exact (exitPlane i _ (md (Set.left_mem_Icc.mpr lw))).2.trans dl
    · exact (exitPlane i _ (md (Set.right_mem_Icc.mpr lw))).2.trans dw
  refine ⟨_,⟨_,path',wind i+d,rfl⟩,?_⟩
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  obtain ⟨x,hx,_,e⟩ := back _ ⟨t,sub ht,rfl⟩
  change x = g t at e
  subst x
  obtain ⟨s,hs,eq⟩ := go t ht
  refine ⟨_,⟨g t,hx,rfl⟩,⟨g t,mg (sub ht),d,fun _ => rfl⟩,s,hs,?_⟩
  rw [shiftFlow Φ hΦ,eq]
  funext j
  simp [f,shift]
  ring

private theorem mkStrips (cert : Returns) (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (T : ℕ) (ε δ W : ℝ) (L : Bool → ℝ) (R : Bool → Set R3) (P : Set (Set R3)),
      1 ≤ T ∧ 0 < ε ∧ 0 < δ ∧ 0 ≤ W ∧
      (∀ i, 0 < L i ∧ L i + W ≤ (T : ℝ)) ∧
      (∃ A ∈ P, ∀ x ∈ A, InBox x) ∧
      (∀ A ∈ P, Set.Nonempty A) ∧
      (∀ A ∈ P, ∀ i, ∃ B ∈ P, ∀ y ∈ B, ∃ x ∈ A, x ∈ R i ∧
        ∃ t ∈ Set.Icc (L i) (L i + W), Φ t x = y) ∧
      (∀ i j, ∀ x ∈ R i, ∀ y ∈ R j, ∀ u ∈ Set.Icc (-1 : ℝ) 0, ∀ v : ℝ,
        |u - v| ≤ δ + W → torusDist (Φ u x) (Φ v y) ≤ ε →
        i = j ∧ |u - v| ≤ δ) := by
  obtain ⟨T,D,W,L,S,P,hT,hW,hD,hL,start,ne,cross,hc,nr⟩ :=
    mkCompact cert Φ hΦ
  let δ := D-W
  have hd : 0 < δ := sub_pos.mpr hD
  obtain ⟨η,hη,sep⟩ := clearance Φ hΦ S D δ hd hc nr
  let ε := η / (2 * Real.exp (2*(1+D)))
  have he : 0 < ε := by unfold ε; positivity
  let R : Bool → Set R3 := fun i => {x | ∃ p ∈ S i, ∃ m : Fin 3 → ℤ,
    ∀ k, x k = p k + (m k : ℝ) * (2 * Real.pi)}
  refine ⟨T,ε,δ,W,L,R,P,hT,he,hd,hW,hL,start,ne,cross,?_⟩
  have near (i j : Bool) (x : R3) (hx : x ∈ R i) (y : R3) (hy : y ∈ R j)
      (u v : ℝ) (hv : -(1+D) ≤ v) (hv' : v ≤ 0) (hvu : v ≤ u) (dt : u-v ≤ D)
      (hxy : torusDist (Φ u x) (Φ v y) ≤ ε) : i = j ∧ u-v ≤ δ := by
    have push := transport Φ hΦ (-v) (by linarith) (Φ u x) (Φ v y)
    rw [← flow_add Φ hΦ,← flow_add Φ hΦ,add_neg_cancel,(hΦ y).1,← sub_eq_add_neg] at push
    have ht : torusDist (Φ (u-v) x) y < η := by
      refine lt_of_le_of_lt (push.trans (mul_le_mul_of_nonneg_right hxy
        (Real.exp_pos _).le)) ?_
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (show 2 * -v ≤ 2*(1+D) by linarith)) he.le)
      unfold ε
      have hpos := Real.exp_pos (2*(1+D))
      field_simp
      linarith
    obtain ⟨p,hp,m,hm⟩ := hx
    obtain ⟨q,hq,l,hl⟩ := hy
    have ex : x = p + shift m := funext hm
    have ey : y = q + shift l := funext hl
    rw [ex,ey,shiftFlow Φ hΦ,invariant] at ht
    exact sep i j p hp q hq _ ⟨by linarith,dt⟩ ht
  intro i j x hx y hy u hu v dt obs
  rw [show δ+W=D by unfold δ; ring,abs_le] at dt
  obtain ⟨lo,hi⟩ := hu
  rcases le_total v u with vu|uv
  · rw [abs_of_nonneg (sub_nonneg.mpr vu)]
    exact near i j x hx y hy u v (by linarith) (by linarith) vu dt.2 obs
  · rw [sym] at obs
    obtain ⟨same,late⟩ := near j i y hy x hx v u (by linarith) hi uv (by linarith) obs
    rw [abs_of_nonpos (sub_nonpos.mpr uv)]
    exact ⟨same.symm,by linarith⟩

private def traceOK (Φ : ℝ → R3 → R3) (R : Bool → Set R3) (L : Bool → ℝ) (W : ℝ) :
    (n : ℕ) → (Fin n → Bool) → R3 → Prop
  | 0, _, _ => True
  | n+1, w, x => x ∈ R (w 0) ∧ ∃ t ∈ Set.Icc (L (w 0)) (L (w 0)+W),
      traceOK Φ R L W n (Fin.tail w) (Φ t x)

theorem entropy_of_returns (cert : Returns) : OpenProblems.QEDM045.Claim := by
  intro Φ hΦ
  obtain ⟨T,ε,δ,W,L,R,P,hT,hε,hδ,hW,hL,⟨A,hA,box⟩,ne,cross,tube⟩ :=
    mkStrips cert Φ hΦ
  have realize (n : ℕ) (w : Fin n → Bool) (B : Set R3) (hb : B ∈ P) :
      ∃ x ∈ B, traceOK Φ R L W n w x := by
    induction n generalizing B with
    | zero =>
      obtain ⟨x,hx⟩ := ne B hb
      exact ⟨x,hx,trivial⟩
    | succ n ih =>
      obtain ⟨C,hc,back⟩ := cross B hb (w 0)
      obtain ⟨y,hy,tail⟩ := ih (Fin.tail w) C hc
      obtain ⟨x,hx,rx,t,ht,eq⟩ := back y hy
      exact ⟨x,hx,rx,t,ht,eq.symm ▸ tail⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨ε,hε,Real.log 2 / T,div_pos (Real.log_pos (by norm_num)) hTpos,?_⟩
  intro N
  let n := T*N
  have hn : N ≤ n := by simpa [n] using Nat.mul_le_mul_right N hT
  choose f hf ok using fun w : Fin N → Bool => realize N w A hA
  have decode (x y : R3)
      (close : ∀ k : ℕ, k < n → torusDist (Φ k x) (Φ k y) ≤ ε)
      (m : ℕ) (w z : Fin m → Bool) (a b : ℝ) (ha : 0 ≤ a)
      (budget : a + T * (m : ℝ) ≤ (n : ℝ)) (drift : |a-b| ≤ δ+W)
      (hx : traceOK Φ R L W m w (Φ a x)) (hy : traceOK Φ R L W m z (Φ b y)) :
      w = z := by
    induction m generalizing a b with
    | zero => exact Subsingleton.elim _ _
    | succ m ih =>
      rw [traceOK] at hx hy
      obtain ⟨rx,t,⟨tl,tu⟩,restx⟩ := hx
      obtain ⟨ry,s,⟨sl,su⟩,resty⟩ := hy
      rw [Nat.cast_succ,mul_add,mul_one] at budget
      let k := ⌊a⌋₊
      have kl : (k : ℝ) ≤ a := Nat.floor_le ha
      have ku : a < (k : ℝ)+1 := Nat.lt_floor_add_one _
      have kn : k < n := by
        have pos : 0 ≤ (T : ℝ)*m := by positivity
        exact_mod_cast (show (k : ℝ) < n by linarith)
      have rel := tube _ _ _ rx _ ry ((k : ℝ)-a) ⟨by linarith,by linarith⟩ ((k : ℝ)-b)
      rw [show (k : ℝ)-a-(k-b) = -(a-b) by ring,abs_neg,
        ← flow_add Φ hΦ,← flow_add Φ hΦ,add_sub_cancel,add_sub_cancel] at rel
      obtain ⟨same,reset⟩ := rel drift (close k kn)
      rw [← same] at sl su
      rw [← flow_add Φ hΦ] at restx resty
      have tail := ih (Fin.tail w) (Fin.tail z) (a+t) (b+s)
        (by linarith [(hL (w 0)).1]) (by linarith [(hL (w 0)).2])
        (by rw [abs_le] at reset ⊢; constructor <;> linarith) restx resty
      funext i
      cases i using Fin.cases with
      | zero => exact same
      | succ i => exact congrFun tail i
  have sep (w z : Fin N → Bool) (diff : w ≠ z) :
      ∃ k : ℕ, k < n ∧ ε < torusDist (Φ k (f w)) (Φ k (f z)) := by
    by_contra! h
    apply diff
    apply decode (f w) (f z) h N w z 0 0 le_rfl
    · simp [n]
    · simp; linarith
    · rw [(hΦ _).1]; exact ok w
    · rw [(hΦ _).1]; exact ok z
  have inj : Function.Injective f := by
    intro w z eq
    by_contra diff
    obtain ⟨k,_,h⟩ := sep w z diff
    rw [eq] at h
    simp [torusDist,circDist] at h
    linarith
  refine ⟨n,hn,Finset.univ.image f,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    exact box _ (hf w)
  · intro x hx y hy diff
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact sep w z (fun h => diff (congrArg f h))
  · have eq : Real.log 2 / T * (n : ℝ) = N * Real.log 2 := by
      dsimp [n]
      rw [Nat.cast_mul]
      field_simp
    rw [eq,Real.exp_nat_mul,Real.exp_log (by norm_num),Finset.card_image_of_injective _ inj]
    simp

end
end ABCCertificate

open Step SectionABC ABCCertificate OpenProblems.QEDM045
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem solution : OpenProblems.QEDM045.Claim := by
  apply entropy_of_returns
  intro Φ hf i
  cases i
  · have ret : Carries Φ P0.src P127.dest 31.655934 31.655960 := OpenProblems.QEDM045Aux.short_return Φ hf
    change Carries Φ P0.src P127.dest 31.655934 (31.655934+1/500)
    intro γ x y path
    obtain ⟨δ,l,w,sub,ac,go⟩ := ret γ x y path
    refine ⟨δ,l,w,sub,ac,?_⟩
    intro t ht
    obtain ⟨s,hs,e⟩ := go t ht
    refine ⟨s,?_,e⟩
    norm_num [Set.mem_Icc] at hs ⊢
    constructor <;> linarith
  · have ret : Carries Φ P128.src P1087.dest 238.168338 238.168531 := OpenProblems.QEDM045Aux.long_return Φ hf
    change Carries Φ P128.src P1087.dest 238.168338 (238.168338+1/500)
    intro γ x y path
    obtain ⟨δ,l,w,sub,ac,go⟩ := ret γ x y path
    refine ⟨δ,l,w,sub,ac,?_⟩
    intro t ht
    obtain ⟨s,hs,e⟩ := go t ht
    refine ⟨s,?_,e⟩
    norm_num [Set.mem_Icc] at hs ⊢
    constructor <;> linarith
