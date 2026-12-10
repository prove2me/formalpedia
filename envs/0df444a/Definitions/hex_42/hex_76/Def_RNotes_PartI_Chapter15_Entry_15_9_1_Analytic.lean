-- Prove2me | Definitions.hex_42.hex_76.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Analytic
-- name    : RNotes_PartI_Chapter15_Entry_15_9_1_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:50.369748+00:00
-- url     : https://prove2.me/theorems/427680fa-37ba-52e8-9177-f6a36dde22cc
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_9_1_Analytic
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_9_1_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_9_1_Analytic of the rnote repository at 968ff9e5.

import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_87.hex_b4.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Real
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Analytic realization of the coefficient certificate and the real
increasing-branch identity. The weight-24 residual is zero by Sturm,
then a nonzero coefficient chooses the signed identity in C[[X]].
-/
namespace RNotes.PartI.Chapter15.Entry1591Analytic

open RNotes RNotes.PartI.Chapter15
open RNotes.PartI.Chapter15.Entry1591Modular
open RNotes.PartI.Chapter15.Entry1591Series
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open UpperHalfPlane Filter Set Function
open scoped Topology BigOperators ModularForm MatrixGroups Manifold

noncomputable section

def diskRow (i j s : ℕ) (q : ℂ) : ℂ :=
  q^s*eulerDisk643 q^i*eulerDisk643 (q^5)^j*
    eulerDisk643 (q^7)^j*eulerDisk643 (q^35)^i

theorem realizes_diskRow (i j s : ℕ) (q : ℂ) (hq : ‖q‖<1) :
    Realizes q (rowPS ℂ i j s) (diskRow i j s q) := by
  unfold rowPS diskRow
  have h1 := realizes_pow (realizes_epD q hq 1 (by decide)) i
  have h5 := realizes_pow (realizes_epD q hq 5 (by decide)) j
  have h7 := realizes_pow (realizes_epD q hq 7 (by decide)) j
  have h35 := realizes_pow (realizes_epD q hq 35 (by decide)) i
  simpa only [pow_one] using
    realizes_mul (realizes_mul (realizes_mul (realizes_mul
      (realizes_X q s) h1) h5) h7) h35

private theorem etaRow_disk (i j s : ℕ) (hs : 36*i+12*j=24*s) (τ : ℍ) :
    A τ^i*B τ^j = diskRow i j s (qnome τ) := by
  have h1 := eta_pow_q 1 i τ
  have h5 := eta_pow_q 5 j τ
  have h7 := eta_pow_q 7 j τ
  have h35 := eta_pow_q 35 i τ
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  simp only [Nat.cast_ofNat] at h5 h7 h35
  unfold A B diskRow
  simp only [mul_pow]
  rw [h1,h5,h7,h35]
  let z : ℂ := (Real.pi:ℂ)*Complex.I*(τ:ℂ)/12
  have he : Complex.exp (z*(i:ℂ))*Complex.exp (z*((5*j:ℕ):ℂ))*
      Complex.exp (z*((7*j:ℕ):ℂ))*Complex.exp (z*((35*i:ℕ):ℂ)) =
      qnome τ^s := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    unfold qnome Function.Periodic.qParam
    simp only [Complex.ofReal_one,div_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hsc : (36:ℂ)*(i:ℂ)+12*(j:ℂ)=24*(s:ℂ) := by exact_mod_cast hs
    dsimp [z]
    push_cast
    linear_combination ((Real.pi:ℂ)*Complex.I*(τ:ℂ)/12)*hsc
  calc
    _ = (Complex.exp (z*(i:ℂ))*Complex.exp (z*((5*j:ℕ):ℂ))*
      Complex.exp (z*((7*j:ℕ):ℂ))*Complex.exp (z*((35*i:ℕ):ℂ))) *
        eulerDisk643 (qnome τ)^i*eulerDisk643 (qnome τ^5)^j*
        eulerDisk643 (qnome τ^7)^j*eulerDisk643 (qnome τ^35)^i := by
      dsimp [z]
      push_cast
      ring
    _ = _ := by rw [he]

theorem realizes_U (τ : ℍ) : Realizes (qnome τ) up (U τ) := by
  rw [U_apply,← mul_one (A τ^2),← pow_zero (B τ),etaRow_disk 2 0 3 (by decide)]
  exact realizes_diskRow 2 0 3 _ (qnome_lt τ)

theorem realizes_V (τ : ℍ) : Realizes (qnome τ) vp (V τ) := by
  rw [V_apply,← one_mul (B τ^2),← pow_zero (A τ),etaRow_disk 0 2 1 (by decide)]
  exact realizes_diskRow 0 2 1 _ (qnome_lt τ)

theorem realizes_H (τ : ℍ) : Realizes (qnome τ) hp (A τ*B τ) := by
  have h := etaRow_disk 1 1 2 (by decide) τ
  simp only [pow_one] at h
  rw [h]
  exact realizes_diskRow 1 1 2 _ (qnome_lt τ)

private theorem qExpansion_eq {k : ℤ} (F : ModularForm Γ k) (p : PowerSeries ℂ)
    (h : ∀ τ : ℍ, Realizes (qnome τ) p (F τ)) :
    UpperHalfPlane.qExpansion 1 (F : ℍ → ℂ)=p := by
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := ModularForm Γ k) (f := F) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 35)
    (fun τ => by simpa only [Realizes,qnome,smul_eq_mul] using h τ) n).symm

private theorem mod_period {k : ℤ} (F : ModularForm Γ k) :
    Periodic ((F : ℍ → ℂ) ∘ ofComplex) (1:ℂ) := by
  simpa using SlashInvariantFormClass.periodic_comp_ofComplex F
    (gamma0_one_mem_strictPeriods 35)

private theorem mod_bdd {k : ℤ} (F : ModularForm Γ k) :
    IsBoundedAtImInfty (F : ℍ → ℂ) := by
  have hi : IsCusp OnePoint.infty Γ :=
    Γ.isCusp_of_mem_strictPeriods (by norm_num : (0:ℝ)<1)
      (gamma0_one_mem_strictPeriods 35)
  exact OnePoint.isBoundedAt_infty_iff.mp (F.bdd_at_cusps' hi)

private theorem mod_cusp_diff {k : ℤ} (F : ModularForm Γ k) :
    DifferentiableOn ℂ (cuspFunction 1 (F : ℍ → ℂ)) (Metric.ball 0 1) :=
  differentiableOn_cuspFunction_ball (by norm_num) (mod_period F)
    F.holo' (mod_bdd F)

private theorem mod_delta {k : ℤ} (F : ModularForm Γ k) (τ : ℍ) :
    δ (F : ℍ → ℂ) τ =
      qnome τ*deriv (cuspFunction 1 (F : ℍ → ℂ)) (qnome τ) := by
  simpa only [qnome,Complex.ofReal_one,div_one] using
    delta_cusp (by norm_num : (0:ℝ)<1) (mod_period F) F.holo' (mod_bdd F) τ

/-- Differentiating the analytic cusp Taylor series gives thetaPS, with
the zero coefficient inserted explicitly. -/
theorem realizes_delta {k : ℤ} (F : ModularForm Γ k) (p : PowerSeries ℂ)
    (h : ∀ τ : ℍ, Realizes (qnome τ) p (F τ)) (τ : ℍ) :
    Realizes (qnome τ) (thetaPS p) (δ (F : ℍ → ℂ) τ) := by
  let C := cuspFunction 1 (F : ℍ → ℂ)
  let q := qnome τ
  have hC : DifferentiableOn ℂ C (Metric.ball 0 1) := mod_cusp_diff F
  have hd := hC.deriv Metric.isOpen_ball
  have hq : q ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball,dist_zero_right,q] using qnome_lt τ
  have ht := Complex.hasSum_taylorSeries_on_ball hd hq
  have hc := qExpansion_eq F p h
  have hcoef (n : ℕ) :
      ((n+1:ℕ):ℂ)*p.coeff (n+1) =
        (n.factorial:ℂ)⁻¹*iteratedDeriv n (deriv C) 0 := by
    rw [← hc,qExpansion_coeff,iteratedDeriv_succ']
    change ((n+1:ℕ):ℂ)*(((Nat.factorial (n+1):ℕ):ℂ)⁻¹*
      iteratedDeriv n (deriv C) 0) = _
    rw [Nat.factorial_succ,Nat.cast_mul]
    have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hn,hf] <;> ring
  have hs : HasSum (fun n : ℕ =>
      (thetaPS p).coeff (n+1)*q^(n+1)) (δ (F:ℍ → ℂ) τ) := by
    rw [mod_delta]
    change HasSum _ (q*deriv C q)
    apply (ht.mul_left q).congr_fun
    intro n
    rw [theta_coeff,hcoef,pow_succ]
    simp only [sub_zero,smul_eq_mul]
    ring
  have hi : Function.Injective (fun n : ℕ => n+1) := by
    intro a b hab
    change a+1=b+1 at hab
    omega
  have he := (hasSum_extend_zero hi).2 hs
  unfold Realizes
  apply he.congr_fun
  intro n
  cases n with
  | zero =>
    rw [Function.extend_apply' _ _ _ (by
      rintro ⟨m,hm⟩
      change m+1=0 at hm
      omega)]
    simp [theta_coeff]
  | succ n =>
    change (thetaPS p).coeff (n+1)*q^(n+1) =
      Function.extend (fun n : ℕ => n+1)
        (fun n => (thetaPS p).coeff (n+1)*q^(n+1)) 0 (n+1)
    rw [hi.extend_apply]

private theorem radd {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) : Realizes q (p+r) (a+b) := by
  unfold Realizes at *
  apply (hp.add hr).congr_fun
  intro n
  simp only [map_add,add_mul]

private theorem rsub {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) : Realizes q (p-r) (a-b) := by
  unfold Realizes at *
  apply (hp.sub hr).congr_fun
  intro n
  simp only [map_sub,sub_mul]

private theorem rscale (c : ℂ) {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) : Realizes q (PowerSeries.C c*p) (c*a) := by
  unfold Realizes at *
  apply (hp.mul_left c).congr_fun
  intro n
  rw [PowerSeries.coeff_C_mul,mul_assoc]

private theorem rscaleNat (m : ℕ) {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) : Realizes q ((m:PowerSeries ℂ)*p) ((m:ℂ)*a) := by
  simpa only [map_natCast] using rscale (m:ℂ) hp

theorem realizes_W (τ : ℍ) : Realizes (qnome τ) wp (W τ) := by
  rw [W_apply]
  exact rsub (realizes_mul (realizes_V τ) (realizes_delta U up realizes_U τ))
    (realizes_mul (realizes_U τ) (realizes_delta V vp realizes_V τ))

private theorem realizes_evenP (τ : ℍ) : Realizes (qnome τ) evenp (evenP τ) := by
  let hu := realizes_U τ
  let hv := realizes_V τ
  rw [evenP_apply]
  unfold evenp
  have h := radd (rsub (rsub (rsub
    (realizes_mul hu (realizes_pow hv 5))
    (rscaleNat 6 (realizes_mul (realizes_pow hu 2) (realizes_pow hv 4))))
    (rscaleNat 9 (realizes_mul (realizes_pow hu 3) (realizes_pow hv 3))))
    (rscaleNat 6 (realizes_mul (realizes_pow hu 4) (realizes_pow hv 2))))
    (realizes_mul (realizes_pow hu 5) hv)
  simpa only [Nat.cast_ofNat,mul_assoc] using h

private theorem realizes_oddP (τ : ℍ) : Realizes (qnome τ) oddp (oddP τ) := by
  let hu := realizes_U τ
  let hv := realizes_V τ
  rw [oddP_apply]
  unfold oddp
  have hfirst : Realizes (qnome τ)
      ((-4:PowerSeries ℂ)*(up*vp^4)) ((-4:ℂ)*(U τ*V τ^4)) := by
    simpa only [map_neg,map_ofNat] using
      rscale (-4:ℂ) (realizes_mul hu (realizes_pow hv 4))
  have h := radd (radd (rsub hfirst
    (rscaleNat 4 (realizes_mul (realizes_pow hu 2) (realizes_pow hv 3))))
    (rscaleNat 4 (realizes_mul (realizes_pow hu 3) (realizes_pow hv 2))))
    (rscaleNat 4 (realizes_mul (realizes_pow hu 4) hv))
  simpa only [Nat.cast_ofNat,mul_assoc] using h

theorem realizes_E (τ : ℍ) : Realizes (qnome τ) ePS (Entry1591Modular.E τ) := by
  unfold ePS
  rw [Entry1591Modular.E_apply]
  simpa only [Nat.cast_ofNat] using
    rsub (realizes_pow (realizes_W τ) 2) (rscaleNat 4 (realizes_evenP τ))

theorem realizes_O (τ : ℍ) : Realizes (qnome τ) oPS (O τ) := by
  unfold oPS
  rw [O_apply]
  simpa only [Nat.cast_ofNat] using rscaleNat 4 (realizes_oddP τ)

theorem realizes_residual (τ : ℍ) : Realizes (qnome τ) residualPS (Entry1591Modular.residual τ) := by
  unfold residualPS
  rw [residual_apply]
  exact rsub (realizes_pow (realizes_E τ) 2)
    (realizes_mul (realizes_mul (realizes_U τ) (realizes_V τ))
      (realizes_pow (realizes_O τ) 2))

theorem residual_zero : Entry1591Modular.residual=0 := by
  refine sturm_theorem 35 24 (by decide) Entry1591Modular.residual ?_
  intro n hn
  change (UpperHalfPlane.qExpansion 1 (Entry1591Modular.residual:ℍ → ℂ)).coeff n=0
  rw [qExpansion_eq Entry1591Modular.residual residualPS realizes_residual]
  exact residual_coeff_zero n (by
    simpa [SturmBound,Gamma0_index_35,cutoff] using hn)

theorem signed_zero : ePS-hp*oPS=0 := by
  have hz : residualPS=0 := by
    rw [← qExpansion_eq Entry1591Modular.residual residualPS realizes_residual,residual_zero]
    exact UpperHalfPlane.qExpansion_zero 1
  have hh : (ePS-hp*oPS)*(ePS+hp*oPS)=0 := by
    calc
      _ = ePS^2-hp^2*oPS^2 := by ring
      _ = residualPS := by unfold residualPS; rw [hp_sq]
      _ = 0 := hz
  exact (mul_eq_zero.mp hh).resolve_right sign_nonzero

theorem analytic_identity (τ : ℍ) :
    Entry1591Modular.E τ = (A τ*B τ)*O τ := by
  have hh := rsub (realizes_E τ) (realizes_mul (realizes_H τ) (realizes_O τ))
  unfold Realizes at hh
  rw [signed_zero] at hh
  have hz : HasSum (fun _ : ℕ => (0:ℂ)) 0 := hasSum_zero
  have hh' : HasSum (fun _ : ℕ => (0:ℂ)) (Entry1591Modular.E τ-A τ*B τ*O τ) := by
    simpa only [map_zero,zero_mul] using hh
  exact sub_eq_zero.mp (hh'.unique hz)

/-! ## Real specialization. -/

def τreal (x : ℝ) (hx : 0<x) (h1 : x<1) : ℍ :=
  ⟨(((-Real.log x/(2*Real.pi):ℝ):ℂ)*Complex.I),by
    have h : 0 < -Real.log x/(2*Real.pi) :=
      div_pos (neg_pos.mpr (Real.log_neg hx h1)) (by positivity)
    simpa only [Complex.mul_I_im,Complex.ofReal_re] using h⟩

theorem qnome_real (x : ℝ) (hx : 0<x) (h1 : x<1) :
    qnome (τreal x hx h1) = (x:ℂ) := by
  unfold qnome Function.Periodic.qParam
  simp only [Complex.ofReal_one]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he :
      2*(Real.pi:ℂ)*Complex.I*(τreal x hx h1:ℂ)/(1:ℂ) =
        (Real.log x:ℂ) := by
    change 2*(Real.pi:ℂ)*Complex.I*
      (((-Real.log x/(2*Real.pi):ℝ):ℂ)*Complex.I)/(1:ℂ)=_
    push_cast
    calc
      _ = -(Real.log x:ℂ)*(Complex.I*Complex.I) := by field_simp [hp] <;> ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [he,← Complex.ofReal_exp,Real.exp_log hx]

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(f x:ℂ) := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast x x hx
  have hf : f x=RNotes.PartI.Chapter02.qPochR x x := by
    unfold f
    rw [← h,Complex.ofReal_re]
  rw [hf,h]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private theorem disk_real (i j s : ℕ) (x : ℝ) (hx : 0<x) (h1 : x<1) :
    diskRow i j s (x:ℂ) =
      ((x^s*f x^i*f (x^5)^j*f (x^7)^j*f (x^35)^i : ℝ):ℂ) := by
  have h (d : ℕ) (hd : d ≠ 0) : |x^d|<1 := by
    rw [abs_of_pos (pow_pos hx d)]
    exact pow_lt_one₀ hx.le h1 hd
  have h0 : |x|<1 := by simpa [abs_of_pos hx] using h1
  unfold diskRow
  have h5 : eulerDisk643 ((x:ℂ)^5)=(f (x^5):ℂ) := by
    simpa only [Complex.ofReal_pow] using euler_real (h 5 (by decide))
  have h7 : eulerDisk643 ((x:ℂ)^7)=(f (x^7):ℂ) := by
    simpa only [Complex.ofReal_pow] using euler_real (h 7 (by decide))
  have h35 : eulerDisk643 ((x:ℂ)^35)=(f (x^35):ℂ) := by
    simpa only [Complex.ofReal_pow] using euler_real (h 35 (by decide))
  rw [euler_real h0,h5,h7,h35]
  push_cast <;> rfl

def bR (x : ℝ) : ℝ := x*(f (x^5)*f (x^7))^2

private theorem bR_pos (x : ℝ) (hx : 0<x) (h1 : x<1) : 0<bR x := by
  have h (d : ℕ) (hd : d≠0) : 0<f (x^d) :=
    Entry1591Real.f_pos (by
      rw [abs_of_pos (pow_pos hx d)]
      exact pow_lt_one₀ hx.le h1 hd)
  unfold bR
  exact mul_pos hx (pow_pos (mul_pos (h 5 (by decide)) (h 7 (by decide))) 2)

private theorem V_real (x : ℝ) (hx : 0<x) (h1 : x<1) :
    V (τreal x hx h1) = (bR x:ℂ) := by
  have h := etaRow_disk 0 2 1 (by decide) (τreal x hx h1)
  simp only [pow_zero,one_mul] at h
  rw [V_apply,h,qnome_real,disk_real 0 2 1 x hx h1]
  unfold bR
  push_cast
  simp only [pow_zero,pow_one,mul_one,one_mul]
  ring

private theorem H_real (x : ℝ) (hx : 0<x) (h1 : x<1) :
    A (τreal x hx h1)*B (τreal x hx h1) =
      ((v35 x*bR x:ℝ):ℂ) := by
  have h := etaRow_disk 1 1 2 (by decide) (τreal x hx h1)
  simp only [pow_one] at h
  rw [h,qnome_real,disk_real 1 1 2 x hx h1]
  have h5 : f (x^5)≠0 := (Entry1591Real.f_pos
    (by rw [abs_of_pos (pow_pos hx 5)]; exact pow_lt_one₀ hx.le h1 (by decide))).ne'
  have h7 : f (x^7)≠0 := (Entry1591Real.f_pos
    (by rw [abs_of_pos (pow_pos hx 7)]; exact pow_lt_one₀ hx.le h1 (by decide))).ne'
  congr 1
  unfold v35 bR
  field_simp [h5,h7] <;> ring

private theorem U_real (x : ℝ) (hx : 0<x) (h1 : x<1) :
    U (τreal x hx h1) = ((v35 x^2*bR x:ℝ):ℂ) := by
  let τ := τreal x hx h1
  have hv : V τ = (bR x:ℂ) := V_real x hx h1
  have hh : A τ*B τ = ((v35 x*bR x:ℝ):ℂ) := H_real x hx h1
  have hn : (bR x:ℂ) ≠ 0 := by exact_mod_cast (bR_pos x hx h1).ne'
  have he : U τ*V τ = (A τ*B τ)^2 := by
    rw [U_apply,V_apply,mul_pow]
  rw [hv,hh] at he
  push_cast at he ⊢
  apply (mul_right_cancel₀ hn)
  linear_combination he

private theorem cusp_value {k : ℤ} (F : ModularForm Γ k)
    (x : ℝ) (hx : 0<x) (h1 : x<1) :
    cuspFunction 1 (F:ℍ → ℂ) (x:ℂ)=F (τreal x hx h1) := by
  have h := eq_cuspFunction (τreal x hx h1) (by norm_num : (1:ℝ)≠0) (mod_period F)
  change cuspFunction 1 (F:ℍ → ℂ) (qnome (τreal x hx h1))=_
    at h
  rw [qnome_real] at h
  exact h

/-- Differentiate the quotient U/V = v35^2 on the real nome interval.
The complex derivative is transported by comp_ofReal; it is not
identified with its real part without justification. -/
private theorem W_real (x : ℝ) (hx : 0<x) (h1 : x<1) :
    W (τreal x hx h1) =
      ((2*x*bR x^2*v35 x*deriv v35 x:ℝ):ℂ) := by
  let τ := τreal x hx h1
  let C := cuspFunction 1 (U:ℍ → ℂ)
  let K := cuspFunction 1 (V:ℍ → ℂ)
  have hC : C (x:ℂ)=U τ := cusp_value U x hx h1
  have hK : K (x:ℂ)=V τ := cusp_value V x hx h1
  have hK0 : K (x:ℂ)≠0 := by
    rw [hK,show V τ=(bR x:ℂ) from V_real x hx h1]
    exact_mod_cast (bR_pos x hx h1).ne'
  have hball : (x:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hx] using h1
  have hdu : DifferentiableAt ℂ C (x:ℂ) :=
    (mod_cusp_diff U).differentiableAt (Metric.isOpen_ball.mem_nhds hball)
  have hdv : DifferentiableAt ℂ K (x:ℂ) :=
    (mod_cusp_diff V).differentiableAt (Metric.isOpen_ball.mem_nhds hball)
  have hd := (hdu.hasDerivAt.div hdv.hasDerivAt hK0).comp_ofReal
  have hlocal : (fun y : ℝ => ((v35 y^2:ℝ):ℂ)) =ᶠ[𝓝 x]
      (fun y : ℝ => C (y:ℂ)/K (y:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨hx,h1⟩)] with y hy
    change ((v35 y^2:ℝ):ℂ)=C (y:ℂ)/K (y:ℂ)
    rw [show C (y:ℂ)=U (τreal y hy.1 hy.2) from cusp_value U y hy.1 hy.2,
      show K (y:ℂ)=V (τreal y hy.1 hy.2) from cusp_value V y hy.1 hy.2,
      U_real y hy.1 hy.2,V_real y hy.1 hy.2]
    push_cast
    have hn : (bR y:ℂ)≠0 := by exact_mod_cast (bR_pos y hy.1 hy.2).ne'
    field_simp [hn]
  have hr : HasDerivAt (fun y : ℝ => v35 y^2)
      (2*v35 x*deriv v35 x) x := by
    have hv := (Entry1591Real.v_hasDerivAt hx h1).differentiableAt.hasDerivAt
    simpa [pow_one] using! hv.fun_pow 2
  have he := (hd.congr_of_eventuallyEq hlocal).deriv.symm.trans hr.ofReal_comp.deriv
  change (deriv C (x:ℂ)*K (x:ℂ)-C (x:ℂ)*deriv K (x:ℂ))/K (x:ℂ)^2 =
    ((2*v35 x*deriv v35 x:ℝ):ℂ) at he
  have hn := (div_eq_iff (pow_ne_zero 2 hK0)).mp he
  rw [W_apply,mod_delta U,mod_delta V,qnome_real]
  change V τ*((x:ℂ)*deriv C (x:ℂ))-U τ*((x:ℂ)*deriv K (x:ℂ))=_
  rw [← hC,← hK]
  have hb : K (x:ℂ)=(bR x:ℂ) := hK.trans (V_real x hx h1)
  rw [hb] at hn ⊢
  push_cast at hn ⊢
  linear_combination (x:ℂ)*hn

theorem squared_derivative (x : ℝ) (hx : 0<x) (h1 : x<1) :
    (v35 x*deriv v35 x)^2 = Entry1591Real.J x^2*Entry1591Real.P (v35 x) := by
  let τ := τreal x hx h1
  have hi := analytic_identity τ
  rw [Entry1591Modular.E_apply,O_apply,evenP_apply,oddP_apply] at hi
  rw [show W τ=((2*x*bR x^2*v35 x*deriv v35 x:ℝ):ℂ) from W_real x hx h1,
    show U τ=((v35 x^2*bR x:ℝ):ℂ) from U_real x hx h1,
    show V τ=(bR x:ℂ) from V_real x hx h1,
    show A τ*B τ=((v35 x*bR x:ℝ):ℂ) from H_real x hx h1] at hi
  have hr : (2*x*bR x^2*v35 x*deriv v35 x)^2-
      4*((v35 x^2*bR x)*bR x^5-6*(v35 x^2*bR x)^2*bR x^4-
      9*(v35 x^2*bR x)^3*bR x^3-6*(v35 x^2*bR x)^4*bR x^2+
      (v35 x^2*bR x)^5*bR x) =
      (v35 x*bR x)*(4*(-4*(v35 x^2*bR x)*bR x^4-
      4*(v35 x^2*bR x)^2*bR x^3+4*(v35 x^2*bR x)^3*bR x^2+
      4*(v35 x^2*bR x)^4*bR x)) := by
    exact_mod_cast hi
  have hfactor : (4*bR x^4)*
      (x^2*(v35 x*deriv v35 x)^2 -
        (v35 x)^2*bR x^2*Entry1591Real.P (v35 x))=0 := by
    rw [Entry1591Real.P_expand]
    linear_combination hr
  have hb := (bR_pos x hx h1).ne'
  have hc := (mul_eq_zero.mp hfactor).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hb))
  have hJ : (v35 x)^2*bR x^2=x^2*Entry1591Real.J x^2 := by
    have h5 : f (x^5)≠0 := (Entry1591Real.f_pos (by
      rw [abs_of_pos (pow_pos hx 5)]
      exact pow_lt_one₀ hx.le h1 (by decide))).ne'
    have h7 : f (x^7)≠0 := (Entry1591Real.f_pos (by
      rw [abs_of_pos (pow_pos hx 7)]
      exact pow_lt_one₀ hx.le h1 (by decide))).ne'
    unfold v35 bR Entry1591Real.J
    field_simp [h5,h7] <;> ring
  rw [hJ] at hc
  apply (mul_left_cancel₀ (pow_ne_zero 2 hx.ne'))
  linear_combination hc

end
end RNotes.PartI.Chapter15.Entry1591Analytic


