-- Prove2me | Definitions.hex_c9.hex_9e.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Jets
-- name    : RNotes_PartI_Chapter07_Entry_7_4_1_Jets
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:39:09.127297+00:00
-- url     : https://prove2.me/theorems/c99e3600-94bc-5b61-8b87-7d1d3b51a5ef
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_4_1_Jets
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_4_1_Jets` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 81 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_4_1_Jets of the rnote repository at a2ae6367.

import Mathlib
import Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! An algebra of analytic expressions with an explicit divided difference
under (a,t) ↦ (a(1-t),t).  The variable t is 1-exp(-x).
Only division by expressions nonzero on the line t=0 is permitted by OK.
The correction recurrence raises the order of the multiplicative defect
without requiring formulas for higher derivatives. -/
namespace RamanujanLostNotebook.PartI.Entry741Jets

open Filter Topology Asymptotics
open RNotes.PartI.Chapter07.Entry_7_4_1

noncomputable section

inductive E where
  | num (r : ℝ)
  | par
  | eps
  | root
  | shift (f : E)
  | add (f g : E)
  | mul (f g : E)
  | neg (f : E)
  | inv (f : E)

instance (n : ℕ) : OfNat E n := ⟨E.num n⟩
instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩
instance : Sub E := ⟨fun f g => E.add f (E.neg g)⟩
instance : Inv E := ⟨E.inv⟩
instance : Div E := ⟨fun f g => E.mul f (E.inv g)⟩

def epow (f : E) : ℕ → E
  | 0 => 1
  | n+1 => epow f n * f

instance : Pow E ℕ := ⟨epow⟩

def move (z : ℝ × ℝ) : ℝ × ℝ := (z.1*(1-z.2),z.2)

@[simp] theorem move_zero (a : ℝ) : move (a,0) = (a,0) := by
  simp [move]

def val : E → ℝ × ℝ → ℝ
  | .num c, _ => c
  | .par, z => z.1
  | .eps, z => z.2
  | .root, z => Real.sqrt (1+4*z.1)
  | .shift f, z => val f (move z)
  | .add f g, z => val f z + val g z
  | .mul f g, z => val f z * val g z
  | .neg f, z => -val f z
  | .inv f, z => (val f z)⁻¹

@[simp] theorem val_num (c : ℝ) (z : ℝ × ℝ) : val (.num c) z=c := rfl
@[simp] theorem val_nat (n : ℕ) (z : ℝ × ℝ) : val (OfNat.ofNat n : E) z=(n:ℝ) := rfl

-- The simplifier's discrimination tree treats literal numerals specially.
@[simp] theorem val_zero (z : ℝ × ℝ) : val (0 : E) z=0 := by
  simpa only [Nat.cast_zero] using val_nat 0 z
@[simp] theorem val_one (z : ℝ × ℝ) : val (1 : E) z=1 := by
  simpa only [Nat.cast_one] using val_nat 1 z
@[simp] theorem val_two (z : ℝ × ℝ) : val (2 : E) z=2 := by
  simpa only [Nat.cast_ofNat] using val_nat 2 z
@[simp] theorem val_four (z : ℝ × ℝ) : val (4 : E) z=4 := by
  simpa only [Nat.cast_ofNat] using val_nat 4 z

@[simp] theorem val_par (z : ℝ × ℝ) : val .par z=z.1 := rfl
@[simp] theorem val_eps (z : ℝ × ℝ) : val .eps z=z.2 := rfl
@[simp] theorem val_root (z : ℝ × ℝ) : val .root z=Real.sqrt (1+4*z.1) := rfl
@[simp] theorem val_shift (f : E) (z : ℝ × ℝ) : val (.shift f) z=val f (move z) := rfl
@[simp] theorem val_add (f g : E) (z : ℝ × ℝ) : val (f+g) z=val f z+val g z := rfl
@[simp] theorem val_mul (f g : E) (z : ℝ × ℝ) : val (f*g) z=val f z*val g z := rfl
@[simp] theorem val_neg (f : E) (z : ℝ × ℝ) : val (-f) z= -val f z := rfl
@[simp] theorem val_sub (f g : E) (z : ℝ × ℝ) : val (f-g) z=val f z-val g z := by
  change val f z + -val g z = _
  ring
@[simp] theorem val_inv (f : E) (z : ℝ × ℝ) : val f⁻¹ z=(val f z)⁻¹ := rfl

-- Induction branches expose constructors, not overloaded operations.
@[simp] theorem val_add_ctor (f g : E) (z : ℝ × ℝ) :
    val (.add f g) z=val f z+val g z := rfl
@[simp] theorem val_mul_ctor (f g : E) (z : ℝ × ℝ) :
    val (.mul f g) z=val f z*val g z := rfl
@[simp] theorem val_neg_ctor (f : E) (z : ℝ × ℝ) :
    val (.neg f) z= -val f z := rfl
@[simp] theorem val_inv_ctor (f : E) (z : ℝ × ℝ) :
    val (.inv f) z=(val f z)⁻¹ := rfl

@[simp] theorem val_div (f g : E) (z : ℝ × ℝ) : val (f/g) z=val f z/val g z := by
  change val f z * (val g z)⁻¹ = _
  rw [div_eq_mul_inv]
@[simp] theorem val_pow (f : E) (n : ℕ) (z : ℝ × ℝ) : val (f^n) z=val f z^n := by
  induction n with
  | zero => change val (1:E) z=val f z^0; simp
  | succ n ih =>
    change val (f^n*f) z=val f z^(n+1)
    rw [val_mul,ih,pow_succ]

def OK : E → ℝ → Prop
  | .num _, _ | .par, _ | .eps, _ | .root, _ => True
  | .shift f, a => OK f a
  | .add f g, a | .mul f g, a => OK f a ∧ OK g a
  | .neg f, a => OK f a
  | .inv f, a => OK f a ∧ val f (a,0) ≠ 0

@[simp] theorem ok_num (c a : ℝ) : OK (.num c) a := trivial
@[simp] theorem ok_nat (n : ℕ) (a : ℝ) : OK (OfNat.ofNat n : E) a := trivial
@[simp] theorem ok_zero (a : ℝ) : OK (0 : E) a := trivial
@[simp] theorem ok_one (a : ℝ) : OK (1 : E) a := trivial
@[simp] theorem ok_two (a : ℝ) : OK (2 : E) a := trivial
@[simp] theorem ok_four (a : ℝ) : OK (4 : E) a := trivial
@[simp] theorem ok_par (a : ℝ) : OK .par a := trivial
@[simp] theorem ok_eps (a : ℝ) : OK .eps a := trivial
@[simp] theorem ok_root (a : ℝ) : OK .root a := trivial
@[simp] theorem ok_shift (f : E) (a : ℝ) : OK (.shift f) a ↔ OK f a := Iff.rfl
@[simp] theorem ok_add (f g : E) (a : ℝ) : OK (f+g) a ↔ OK f a ∧ OK g a := Iff.rfl
@[simp] theorem ok_mul (f g : E) (a : ℝ) : OK (f*g) a ↔ OK f a ∧ OK g a := Iff.rfl
@[simp] theorem ok_neg (f : E) (a : ℝ) : OK (-f) a ↔ OK f a := Iff.rfl
@[simp] theorem ok_sub (f g : E) (a : ℝ) : OK (f-g) a ↔ OK f a ∧ OK g a := Iff.rfl
@[simp] theorem ok_inv (f : E) (a : ℝ) : OK f⁻¹ a ↔ OK f a ∧ val f (a,0)≠0 := Iff.rfl
@[simp] theorem ok_div (f g : E) (a : ℝ) :
    OK (f/g) a ↔ OK f a ∧ OK g a ∧ val g (a,0)≠0 := Iff.rfl
theorem ok_pow (f : E) (n : ℕ) (a : ℝ) (h : OK f a) : OK (f^n) a := by
  induction n with
  | zero => exact ok_nat 1 a
  | succ n ih =>
    change OK (f^n*f) a
    exact (ok_mul _ _ _).2 ⟨ih,h⟩

private theorem move_tendsto (a : ℝ) :
    Tendsto move (nhds (a,(0:ℝ))) (nhds (a,(0:ℝ))) := by
  have h : Continuous move := by unfold move; fun_prop
  have ht : Tendsto move (nhds (a,(0:ℝ))) (nhds (move (a,0))) := h.continuousAt.tendsto
  simpa only [move_zero] using ht

theorem val_analytic (f : E) (a : ℝ) (ha : -1/4<a) (hf : OK f a) :
    AnalyticAt ℝ (val f) (a,0) := by
  induction f with
  | num c => exact analyticAt_const
  | par => exact analyticAt_fst
  | eps => exact analyticAt_snd
  | root =>
    have hpos : 0<1+4*a := by linarith
    have hbase : AnalyticAt ℝ (fun z : ℝ×ℝ => 1+4*z.1) (a,0) :=
      (analyticAt_const (v := (1:ℝ))).add ((analyticAt_const (v := (4:ℝ))).mul analyticAt_fst)
    have hl : AnalyticAt ℝ (fun z : ℝ×ℝ => Real.log (1+4*z.1)) (a,0) :=
      AnalyticAt.comp (f := fun z : ℝ×ℝ => 1+4*z.1)
        (x := (a,(0:ℝ))) (analyticAt_log hpos) hbase
    have h := (hl.mul (analyticAt_const (v := (1/2:ℝ)))).rexp'
    apply h.congr
    filter_upwards [hbase.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)] with z hz
    change Real.exp (Real.log (1+4*z.1)*(1/2:ℝ))=Real.sqrt (1+4*z.1)
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hz]
  | shift f ih =>
    have h1 : AnalyticAt ℝ (fun z : ℝ×ℝ => z.1*(1-z.2)) (a,0) :=
      analyticAt_fst.mul ((analyticAt_const (v := (1:ℝ))).sub analyticAt_snd)
    have h2 : AnalyticAt ℝ (val f) (move (a,0)) := by
      simpa only [move_zero] using ih hf
    exact AnalyticAt.comp₂ (h := val f) h2 h1 analyticAt_snd
  | add f g ihf ihg =>
    exact (ihf hf.1).add (ihg hf.2)
  | mul f g ihf ihg =>
    exact (ihf hf.1).mul (ihg hf.2)
  | neg f ih => exact (ih hf).neg
  | inv f ih => exact (ih hf.1).inv hf.2

/-- Symbolic divided difference. No division by the small variable. -/
def delta : E → E
  | .num _ => 0
  | .par => -.par
  | .eps => 0
  | .root => (-4:E)*E.par / (E.shift .root + .root)
  | .shift f => .shift (delta f)
  | .add f g => delta f + delta g
  | .mul f g => delta f * E.shift g + f * delta g
  | .neg f => -delta f
  | .inv f => -delta f / (E.shift f * f)

theorem ok_delta (f : E) (a : ℝ) (ha : -1/4<a) (hf : OK f a) :
    OK (delta f) a := by
  induction f with
  | num c => simp [delta]
  | par => simp [delta]
  | eps => simp [delta]
  | root =>
    have h : 0<Real.sqrt (1+4*a) := Real.sqrt_pos.2 (by linarith)
    simp [delta,show Real.sqrt (1+4*a)+Real.sqrt (1+4*a)≠0 by linarith]
  | shift f ih => exact ih hf
  | add f g ihf ihg =>
    simp only [delta,ok_add]
    exact ⟨ihf hf.1,ihg hf.2⟩
  | mul f g ihf ihg =>
    simp only [delta,ok_add,ok_mul,ok_shift]
    exact ⟨⟨ihf hf.1,hf.2⟩,⟨hf.1,ihg hf.2⟩⟩
  | neg f ih => exact ih hf
  | inv f ih =>
    simp only [delta,ok_div,ok_neg,ok_mul,ok_shift,val_mul,val_shift,move_zero]
    exact ⟨ih hf.1,⟨hf.1,hf.1⟩,mul_ne_zero hf.2 hf.2⟩

theorem delta_eq (f : E) (a : ℝ) (ha : -1/4<a) (hf : OK f a) :
    ∀ᶠ z in nhds (a,(0:ℝ)), val (E.shift f) z = val f z+z.2*val (delta f) z := by
  induction f with
  | num c => exact Eventually.of_forall fun z => by simp [delta]
  | par => exact Eventually.of_forall fun z => by simp [delta,move] <;> ring
  | eps => exact Eventually.of_forall fun z => by simp [delta,move]
  | root =>
    have hpos : 0<1+4*a := by linarith
    have hc : Continuous (fun z : ℝ×ℝ => 1+4*z.1) := by fun_prop
    have h1 : ∀ᶠ z : ℝ×ℝ in nhds (a,(0:ℝ)), 0<1+4*z.1 :=
      hc.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)
    filter_upwards [h1,(move_tendsto a).eventually h1] with z hz hw
    have hden : Real.sqrt (1+4*(move z).1)+Real.sqrt (1+4*z.1)≠0 :=
      (add_pos (Real.sqrt_pos.2 hw) (Real.sqrt_pos.2 hz)).ne'
    have he : Real.sqrt (1+4*(move z).1)-Real.sqrt (1+4*z.1) =
        (-4*z.1*z.2)/(Real.sqrt (1+4*(move z).1)+Real.sqrt (1+4*z.1)) := by
      apply (eq_div_iff hden).2
      have h := Real.sq_sqrt hw.le
      have h' := Real.sq_sqrt hz.le
      dsimp only [move] at h ⊢
      nlinarith only [h,h']
    simp only [delta,val_shift,val_root,val_div,val_mul,val_neg,val_four,val_par,
      val_add,val_add_ctor,val_mul_ctor,val_neg_ctor,val_inv_ctor]
    linear_combination he
  | shift f ih =>
    filter_upwards [(move_tendsto a).eventually (ih hf)] with z hz
    exact hz
  | add f g ihf ihg =>
    filter_upwards [ihf hf.1,ihg hf.2] with z hz hw
    simp only [delta,val_add,val_add_ctor,val_shift] at hz hw ⊢
    rw [hz,hw]
    ring
  | mul f g ihf ihg =>
    filter_upwards [ihf hf.1,ihg hf.2] with z hz hw
    simp only [delta,val_mul,val_mul_ctor,val_shift,val_add,val_add_ctor] at hz hw ⊢
    rw [hz,hw]
    ring
  | neg f ih =>
    filter_upwards [ih hf] with z hz
    simp only [delta,val_shift,val_neg,val_neg_ctor] at hz ⊢
    rw [hz]
    ring
  | inv f ih =>
    have hne : ∀ᶠ z in nhds (a,(0:ℝ)), val f z≠0 :=
      (val_analytic f a ha hf.1).continuousAt.tendsto.eventually (eventually_ne_nhds hf.2)
    filter_upwards [ih hf.1,hne,(move_tendsto a).eventually hne] with z hz h0 h1
    simp only [delta,val_shift,val_inv,val_inv_ctor,val_div,val_neg,val_neg_ctor,
      val_mul,val_mul_ctor] at hz ⊢
    field_simp [h0,h1]
    linear_combination -hz

def lead : E := 2/(1+E.root)
def B : E := E.shift E.par

theorem lead_val (z : ℝ×ℝ) : val lead z=leadingFactor z.1 := by
  simp [lead,leadingFactor]

theorem ok_lead (a : ℝ) : OK lead a := by
  simp [lead,show 1+Real.sqrt (1+4*a)≠0 by positivity]

theorem lead_pos (a : ℝ) : 0<leadingFactor a := by unfold leadingFactor; positivity

theorem lead_lt_two (a : ℝ) (ha : -1/4<a) : leadingFactor a<2 := by
  have hs : 0<Real.sqrt (1+4*a) := Real.sqrt_pos.2 (by linarith)
  unfold leadingFactor
  apply (div_lt_iff₀ (by positivity : 0<1+Real.sqrt (1+4*a))).2
  linarith

theorem lead_eq (a : ℝ) (ha : -1/4<a) :
    leadingFactor a + a*leadingFactor a^2=1 := by
  have hs := Real.sq_sqrt (show 0≤1+4*a by linarith)
  unfold leadingFactor
  have hn : 1+Real.sqrt (1+4*a)≠0 := by positivity
  field_simp [hn]
  nlinarith only [hs]

theorem diagonal (a : ℝ) (ha : -1/4<a) :
    1+2*a*leadingFactor a=Real.sqrt (1+4*a) := by
  let s := Real.sqrt (1+4*a)
  have hs : s^2=1+4*a := Real.sq_sqrt (by linarith)
  have hn : 1+s≠0 := by dsimp only [s]; positivity
  change 1+2*a*(2/(1+s))=s
  apply mul_right_cancel₀ hn
  calc
    (1+2*a*(2/(1+s)))*(1+s) = 1+s+4*a := by
      field_simp [hn] <;> ring
    _ = s*(1+s) := by linear_combination -hs

/-- At stage n, p is the approximate value, k witnesses p-lead=t*k,
and d witnesses p(1+B*shift p)-1=t^(n+1)*d. -/
structure Jet where
  p : E
  k : E
  d : E

def initial : Jet :=
  ⟨lead,0,lead*(B*delta lead-E.par*lead)⟩

def corr (j : Jet) : E := -j.d/E.root

def advance (n : ℕ) (j : Jet) : Jet :=
  let c := corr j
  ⟨j.p+E.eps^(n+1)*c,
   j.k+E.eps^n*c,
   c*(2*B*j.k-2*E.par*lead+B*delta j.p)
     +j.p*B*delta c+E.eps^n*c*B*E.shift c⟩

def jet : ℕ → Jet
  | 0 => initial
  | n+1 => advance n (jet n)

def defect (p : E) (z : ℝ×ℝ) : ℝ :=
  val p z*(1+val B z*val p (move z))-1

theorem val_B (z : ℝ×ℝ) : val B z=z.1*(1-z.2) := rfl

-- Normalize each projection separately; in particular the small variable
-- at move z is definitionally z.2. Keep corr opaque in the algebra.
private theorem advance_p_val (n : ℕ) (j : Jet) (z : ℝ×ℝ) :
    val (advance n j).p z=val j.p z+z.2^(n+1)*val (corr j) z := by
  simp only [advance,val_add,val_mul,val_pow,val_eps]

private theorem advance_k_val (n : ℕ) (j : Jet) (z : ℝ×ℝ) :
    val (advance n j).k z=val j.k z+z.2^n*val (corr j) z := by
  simp only [advance,val_add,val_mul,val_pow,val_eps]

private theorem advance_d_val (n : ℕ) (j : Jet) (z : ℝ×ℝ) :
    val (advance n j).d z=
      val (corr j) z*(2*val B z*val j.k z-2*z.1*val lead z+
        val B z*val (delta j.p) z)+
      val j.p z*val B z*val (delta (corr j)) z+
      z.2^n*val (corr j) z*val B z*val (corr j) (move z) := by
  simp only [advance,val_add,val_mul,val_sub,val_pow,val_eps,val_two,val_par,val_shift]

-- An ordinary polynomial identity for the corrected multiplicative defect.
-- w stands for t^n, so no symbolic natural powers need be normalized here.
private theorem advance_defect_algebra
    (a t w p l k d c dp dc : ℝ)
    (hp : p=l+t*k)
    (hd : p*(1+(a*(1-t))*(p+t*dp))-1=t*w*d)
    (hc : d+c*(1+2*a*l)=0) :
    (p+t*w*c)*(1+(a*(1-t))*(p+t*dp+t*w*(c+t*dc)))-1 =
      t*t*w*(c*(2*(a*(1-t))*k-2*a*l+(a*(1-t))*dp)+
        p*(a*(1-t))*dc+w*c*(a*(1-t))*(c+t*dc)) := by
  rw [hp] at hd ⊢
  linear_combination hd + t*w*hc

theorem jet_ok (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    OK (jet n).p a ∧ OK (jet n).k a ∧ OK (jet n).d a := by
  have hroot : Real.sqrt (1+4*a)≠0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hB : OK B a := by simp [B]
  have hL := ok_lead a
  induction n with
  | zero =>
    simp [jet,initial,hL,hB,ok_delta lead a ha hL]
  | succ n ih =>
    let j := jet n
    have hp : OK j.p a := ih.1
    have hk : OK j.k a := ih.2.1
    have hd : OK j.d a := ih.2.2
    have hc : OK (corr j) a := by simp [corr,hd,hroot]
    have hdP := ok_delta j.p a ha hp
    have hdC := ok_delta (corr j) a ha hc
    have hpow (m : ℕ) : OK (E.eps^m) a := ok_pow _ _ _ (ok_eps _)
    change OK (advance n j).p a ∧ OK (advance n j).k a ∧ OK (advance n j).d a
    simp [advance,hp,hk,hc,hdP,hdC,hpow,hB,hL]

theorem jet_invariant (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    ∀ᶠ z in nhds (a,(0:ℝ)),
      val (jet n).p z=val lead z+z.2*val (jet n).k z ∧
      defect (jet n).p z=z.2^(n+1)*val (jet n).d z := by
  have hev : ∀ᶠ z : ℝ×ℝ in nhds (a,(0:ℝ)), -1/4<z.1 :=
    continuous_fst.continuousAt.tendsto.eventually (eventually_gt_nhds ha)
  induction n with
  | zero =>
    filter_upwards [hev,delta_eq lead a ha (ok_lead a)] with z hz hd
    have hl := lead_eq z.1 hz
    simp only [jet,initial,defect,val_add,val_mul,val_sub,val_zero,val_par,val_shift,val_B,pow_one]
    rw [show val lead (move z)=val lead z+z.2*val (delta lead) z from hd]
    rw [lead_val]
    constructor
    · ring
    · linear_combination hl
  | succ n ih =>
    let j := jet n
    let c := corr j
    have hj := jet_ok n a ha
    have hdok : OK j.d a := hj.2.2
    have hroot : Real.sqrt (1+4*a)≠0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hc : OK c a := by
      change OK (-j.d/E.root) a
      exact (ok_div _ _ _).2 ⟨(ok_neg _ _).2 hdok, ok_root a, hroot⟩
    filter_upwards [ih,hev,delta_eq j.p a ha hj.1,delta_eq c a ha hc] with z hz hza hdp hdc
    have hdiag := diagonal z.1 hza
    have hr : Real.sqrt (1+4*z.1)≠0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hcancel : val j.d z+val c z*(1+2*z.1*val lead z)=0 := by
      rw [lead_val,hdiag]
      change val j.d z+(-val j.d z / Real.sqrt (1+4*z.1))*Real.sqrt (1+4*z.1)=0
      field_simp [hr] <;> ring
    have hP : val j.p z=val lead z+z.2*val j.k z := hz.1
    have hD : val j.p z*(1+val B z*val j.p (move z))-1=
        z.2^(n+1)*val j.d z := hz.2
    have hshiftP : val j.p (move z)=val j.p z+z.2*val (delta j.p) z := hdp
    have hshiftC : val c (move z)=val c z+z.2*val (delta c) z := hdc
    change val (advance n j).p z=val lead z+z.2*val (advance n j).k z ∧
      defect (advance n j).p z=z.2^(n+2)*val (advance n j).d z
    constructor
    · rw [advance_p_val,advance_k_val]
      change val j.p z+z.2^(n+1)*val c z =
        val lead z+z.2*(val j.k z+z.2^n*val c z)
      rw [hP,pow_succ]
      ring
    · unfold defect
      rw [advance_p_val n j z,advance_p_val n j (move z),advance_d_val n j z]
      change (val j.p z+z.2^(n+1)*val c z)*
        (1+val B z*(val j.p (move z)+z.2^(n+1)*val c (move z)))-1=
        z.2^(n+2)*(val c z*(2*val B z*val j.k z-2*z.1*val lead z+
          val B z*val (delta j.p) z)+val j.p z*val B z*val (delta c) z+
          z.2^n*val c z*val B z*val c (move z))
      rw [hshiftP,hshiftC,val_B]
      have hd' : val j.p z*(1+(z.1*(1-z.2))*
          (val j.p z+z.2*val (delta j.p) z))-1=
            z.2*z.2^n*val j.d z := by
        rw [hshiftP,val_B,pow_succ] at hD
        calc
          _ = z.2^n*z.2*val j.d z := hD
          _ = _ := by ring
      have hh := advance_defect_algebra z.1 z.2 (z.2^n)
        (val j.p z) (val lead z) (val j.k z) (val j.d z)
        (val c z) (val (delta j.p) z) (val (delta c) z) hP hd' hcancel
      have hpow1 : z.2^(n+1)=z.2*z.2^n := by rw [pow_succ]; ring
      have hpow2 : z.2^(n+2)=z.2*z.2*z.2^n := by
        rw [show n+2=(n+1)+1 by omega,pow_succ,hpow1]
        ring
      rw [hpow1,hpow2]
      exact hh

theorem jet_at_zero (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    val (jet n).p (a,0)=leadingFactor a := by
  simpa only [zero_mul,add_zero,lead_val] using
    (jet_invariant n a ha).self_of_nhds.1

theorem jet_analytic (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    AnalyticAt ℝ (val (jet n).p) (a,0) :=
  val_analytic _ _ ha (jet_ok n a ha).1

end
end RamanujanLostNotebook.PartI.Entry741Jets


