-- Prove2me | Definitions.hex_05.hex_89.Def_RNotes_PartI_Chapter17_Degree39Sturm
-- name    : RNotes_PartI_Chapter17_Degree39Sturm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:02:13.945811+00:00
-- url     : https://prove2.me/theorems/058925e0-81a9-54c2-93d2-5e00d7643b9e
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Degree39Sturm
-- statement:
--   Support module `RNotes.PartI.Chapter17.Degree39Sturm` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Degree39Sturm of the rnote repository at 4d5ddaa8.

import Definitions.hex_27.hex_20.Def_RNotes_PartI_Chapter17_Degree39Certificate
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Six positive eta-products of weight six at level 156 suffice:
they are the six pairwise products of the three cleared theta variables.
The weight-24 expression has a common formal X^80 factor. -/
namespace RNotes.PartI.Chapter17.Degree39Sturm

open RNotes RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter15.Entry1591Series
  (epD Realizes realizes_X realizes_mul realizes_pow realizes_epD eta_pow_q qnome qnome_lt)
open RNotes.PartI.Chapter17.Degree39Certificate
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open UpperHalfPlane Filter Set
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section

private abbrev MF (k : ℤ) := ModularForm (Gamma0Real 156) k
private def aa : Fin 6 → ℕ := ![0,1,2,2,3,4]
private def bb : Fin 6 → ℕ := ![6,3,3,0,0,0]
private def cc : Fin 6 → ℕ := ![0,2,1,4,3,2]
private def ss : Fin 6 → ℕ := ![0,5,0,10,5,0]

private def er (i : Fin 6) (d : ℕ) : ℤ :=
  if d=1 ∨ d=39 then (aa i:ℤ) else
  if d=2 ∨ d=78 then (bb i:ℤ) else
  if d=4 ∨ d=156 then (cc i:ℤ) else 0

private theorem divs156 : (156:ℕ).divisors={1,2,3,4,6,12,13,26,39,52,78,156} := by
  decide +kernel

private theorem criterion (i : Fin 6) : EtaQuotientCriterion 156 (er i) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,?_,?_,?_,?_⟩
  · rw [etaQuotientWeight_eq_iff,divs156]
    fin_cases i <;> decide +kernel
  · rw [etaInfinityNumerator,divs156]
    fin_cases i <;> decide +kernel
  · rw [etaZeroNumerator,divs156]
    fin_cases i <;> decide +kernel
  · refine ⟨(39:ℚ)^3*2^(bb i)*4^(cc i),?_⟩
    fin_cases i <;> norm_num [etaCharacterArgument,divs156,er,aa,bb,cc,
      Finset.prod_insert,_root_.zpow_natCast]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold er
    split_ifs <;> positivity

private def form (i : Fin 6) : MF 6 :=
  (etaQuotientModularCriterion 156 (er i) 6 (criterion i)).choose

private theorem form_eq (i : Fin 6) (τ : ℍ) :
    form i τ = etaQuotient 156 (er i) (τ:ℂ) :=
  (etaQuotientModularCriterion 156 (er i) 6 (criterion i)).choose_spec τ

private theorem form_eta (i : Fin 6) (τ : ℍ) :
    form i τ = ModularForm.eta (τ:ℂ)^(aa i) *
      ModularForm.eta (39*(τ:ℂ))^(aa i) *
      ModularForm.eta (2*(τ:ℂ))^(bb i) *
      ModularForm.eta (78*(τ:ℂ))^(bb i) *
      ModularForm.eta (4*(τ:ℂ))^(cc i) *
      ModularForm.eta (156*(τ:ℂ))^(cc i) := by
  rw [form_eq,etaQuotient,divs156]
  norm_num [er,Finset.prod_insert,_root_.zpow_natCast]
  ring

def rowDisk (a b c s : ℕ) (q : ℂ) : ℂ :=
  q^s *
    eulerDisk643 (q^1)^a *
    eulerDisk643 (q^39)^a *
    eulerDisk643 (q^2)^b *
    eulerDisk643 (q^78)^b *
    eulerDisk643 (q^4)^c *
    eulerDisk643 (q^156)^c

theorem realizes_row (a b c s : ℕ) (q : ℂ) (hq : ‖q‖<1) :
    Realizes q (rowPS ℂ a b c s) (rowDisk a b c s q) := by
  unfold rowPS rowDisk
  exact realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q s) (realizes_pow (realizes_epD q hq 1 (by decide)) a)) (realizes_pow (realizes_epD q hq 39 (by decide)) a)) (realizes_pow (realizes_epD q hq 2 (by decide)) b)) (realizes_pow (realizes_epD q hq 78 (by decide)) b)) (realizes_pow (realizes_epD q hq 4 (by decide)) c)) (realizes_pow (realizes_epD q hq 156 (by decide)) c)

private theorem row_exponent (i : Fin 6) :
    40*aa i+80*bb i+160*cc i=24*(20+ss i) := by
  fin_cases i <;> decide

private theorem form_apply (i : Fin 6) (τ : ℍ) :
    form i τ = rowDisk (aa i) (bb i) (cc i) (20+ss i) (qnome τ) := by
  have h1 := eta_pow_q 1 (aa i) τ
  have h39 := eta_pow_q 39 (aa i) τ
  have h2 := eta_pow_q 2 (bb i) τ
  have h78 := eta_pow_q 78 (bb i) τ
  have h4 := eta_pow_q 4 (cc i) τ
  have h156 := eta_pow_q 156 (cc i) τ
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  simp only [Nat.cast_ofNat] at h39 h2 h78 h4 h156
  rw [form_eta,h1,h39,h2,h78,h4,h156]
  let z : ℂ := (Real.pi:ℂ)*Complex.I*(τ:ℂ)/12
  have he :
      Complex.exp (z*(aa i:ℂ)) *
        Complex.exp (z*((39*aa i:ℕ):ℂ)) *
        Complex.exp (z*((2*bb i:ℕ):ℂ)) *
        Complex.exp (z*((78*bb i:ℕ):ℂ)) *
        Complex.exp (z*((4*cc i:ℕ):ℂ)) *
        Complex.exp (z*((156*cc i:ℕ):ℂ)) =
        qnome τ^(20+ss i) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,
      ← Complex.exp_add,← Complex.exp_add]
    unfold qnome Function.Periodic.qParam
    simp only [Complex.ofReal_one,div_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (40:ℂ)*(aa i:ℂ)+80*(bb i:ℂ)+160*(cc i:ℂ) =
        24*((20+ss i:ℕ):ℂ) := by exact_mod_cast row_exponent i
    dsimp [z]
    push_cast at hc ⊢
    linear_combination ((Real.pi:ℂ)*Complex.I*(τ:ℂ)/12)*hc
  unfold rowDisk
  rw [← he]
  simp only [pow_one]
  dsimp [z]
  push_cast
  ring

private def qexp {k : ℤ} (f : MF k) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (f:ℍ → ℂ)

private theorem qexp_row (i : Fin 6) :
    qexp (form i) = PowerSeries.X^20*rowPS ℂ (aa i) (bb i) (cc i) (ss i) := by
  have he : rowPS ℂ (aa i) (bb i) (cc i) (20+ss i) =
      PowerSeries.X^20*rowPS ℂ (aa i) (bb i) (cc i) (ss i) := by
    unfold rowPS
    rw [pow_add]
    ring
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := MF 6) (f := form i) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 156)
    (fun τ => by
      have h := realizes_row (aa i) (bb i) (cc i) (20+ss i) (qnome τ) (qnome_lt τ)
      rw [he,← form_apply] at h
      simpa only [Realizes,qnome,smul_eq_mul] using h) n).symm

private def sc {k : ℤ} (n : ℕ) (f : MF k) : MF k := (n:ℂ) • f

private theorem qexp_add {k : ℤ} (f g : MF k) :
    qexp (f+g)=qexp f+qexp g :=
  ModularForm.qExpansion_add (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 156) f g

private theorem qexp_sub {k : ℤ} (f g : MF k) :
    qexp (f-g)=qexp f-qexp g :=
  ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 156) f g

private theorem qexp_mul {k l : ℤ} (f : MF k) (g : MF l) :
    qexp (f.mul g)=qexp f*qexp g :=
  ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 156) f g

private theorem qexp_sc {k : ℤ} (n : ℕ) (f : MF k) :
    qexp (sc n f)=(n:PowerSeries ℂ)*qexp f := by
  have hcoe : (↑(sc n f) : ℍ → ℂ) = (n:ℂ) • (f:ℍ → ℂ) := by
    funext τ
    rfl
  unfold qexp
  rw [hcoe,ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 156) (n:ℂ) f,
    PowerSeries.smul_eq_C_mul,map_natCast]

-- Normalize the weight explicitly before using the additive structure.
-- The transport leaves the underlying holomorphic function unchanged.
private def mulAt (m : ℤ) {k l : ℤ} (f : MF k) (g : MF l)
    (h : k+l=m) : MF m :=
  ModularForm.mcast h (f.mul g) rfl

private theorem qexp_mulAt (m : ℤ) {k l : ℤ} (f : MF k) (g : MF l)
    (h : k+l=m) :
    qexp (mulAt m f g h)=qexp f*qexp g := by
  unfold qexp mulAt
  rw [ModularForm.qExpansion_mcast]
  exact ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 156) f g

private def mA : MF 6 := form 0
private def mB : MF 6 := sc 2 (form 1)+form 2
private def mC : MF 6 := sc 4 (form 3)+sc 4 (form 4)+form 5
private def mD : MF 6 := sc 2 (form 4)
private def mP : MF 6 := mA-mB
private def mL : MF 6 := mA+mD
private def mM : MF 6 := sc 5 mD-mC
private def mT : MF 18 :=
  mulAt 18 (mulAt 12 mL mL (by norm_num)) mC (by norm_num) +
    mulAt 18 mA (mulAt 12 mM mM (by norm_num)) (by norm_num) +
    sc 2 (mulAt 18 (mulAt 12 mL mM (by norm_num)) mB (by norm_num))
private def mR : MF 12 := mP.mul (mA-sc 2 mB+mC)-sc 16 (mA.mul mD)
private def mH : MF 6 := mA+mC-sc 2 mD
private def mainForm : MF 24 :=
  sc 4 (mulAt 24 mP mT (by norm_num)) -
    mulAt 24 mR (mulAt 12 mH mH (by norm_num)) (by norm_num)

-- Factor the six rows before expanding the degree-four polynomial.
-- In particular, ring never has to expand all the eta-product powers
-- of every summand of mainForm.
private theorem rowPS_pair (a b c s a' b' c' s' : ℕ) :
    rowPS ℂ (a+a') (b+b') (c+c') (s+s') =
      rowPS ℂ a b c s * rowPS ℂ a' b' c' s' := by
  simp only [rowPS,pow_add]
  ring

/-- The q-expansion of `mainForm` in terms of those of `mA`, `mB`, `mC`, `mD`,
when all four share the factor `s`. -/
theorem main_combination {R : Type*} [CommRing R] (s a b c d qa qb qc qd : R)
    (ha : qa = s*a) (hb : qb = s*b) (hc : qc = s*c) (hd : qd = s*d) :
    4*((qa-qb)*((qa+qd)*(qa+qd)*qc+qa*((5*qd-qc)*(5*qd-qc))+2*((qa+qd)*(5*qd-qc)*qb)))-
      ((qa-qb)*(qa-2*qb+qc)-16*(qa*qd))*((qa+qc-2*qd)*(qa+qc-2*qd)) =
      s^4*G a b c d := by
  subst ha hb hc hd
  unfold G
  ring

private theorem qexp_main :
    qexp mainForm = PowerSeries.X^80 *
      G (uPS ℂ*uPS ℂ) (uPS ℂ*(vPS ℂ+wPS ℂ))
        ((vPS ℂ+wPS ℂ)*(vPS ℂ+wPS ℂ)) (vPS ℂ*wPS ℂ) := by
  have hr0 : rowPS ℂ 0 6 0 0 = uPS ℂ*uPS ℂ :=
    rowPS_pair 0 3 0 0 0 3 0 0
  have hr1 : rowPS ℂ 1 3 2 5 = uPS ℂ*rowPS ℂ 1 0 2 5 :=
    rowPS_pair 0 3 0 0 1 0 2 5
  have hr2 : rowPS ℂ 2 3 1 0 = uPS ℂ*wPS ℂ :=
    rowPS_pair 0 3 0 0 2 0 1 0
  have hr3 : rowPS ℂ 2 0 4 10 = rowPS ℂ 1 0 2 5*rowPS ℂ 1 0 2 5 :=
    rowPS_pair 1 0 2 5 1 0 2 5
  have hr4 : rowPS ℂ 3 0 3 5 = rowPS ℂ 1 0 2 5*wPS ℂ :=
    rowPS_pair 1 0 2 5 2 0 1 0
  have hr5 : rowPS ℂ 4 0 2 0 = wPS ℂ*wPS ℂ :=
    rowPS_pair 2 0 1 0 2 0 1 0
  have hA : qexp mA = PowerSeries.X^20*(uPS ℂ*uPS ℂ) := by
    simp only [mA,qexp_row]
    change PowerSeries.X^20*rowPS ℂ 0 6 0 0 = _
    rw [hr0]
  have hB : qexp mB = PowerSeries.X^20*(uPS ℂ*(vPS ℂ+wPS ℂ)) := by
    simp only [mB,qexp_add,qexp_sc,qexp_row,Nat.cast_ofNat]
    change (2:PowerSeries ℂ)*(PowerSeries.X^20*rowPS ℂ 1 3 2 5) +
      PowerSeries.X^20*rowPS ℂ 2 3 1 0 = _
    rw [hr1,hr2]
    unfold vPS
    ring
  have hC : qexp mC = PowerSeries.X^20*((vPS ℂ+wPS ℂ)*(vPS ℂ+wPS ℂ)) := by
    simp only [mC,qexp_add,qexp_sc,qexp_row,Nat.cast_ofNat]
    change (4:PowerSeries ℂ)*(PowerSeries.X^20*rowPS ℂ 2 0 4 10) +
      4*(PowerSeries.X^20*rowPS ℂ 3 0 3 5) +
      PowerSeries.X^20*rowPS ℂ 4 0 2 0 = _
    rw [hr3,hr4,hr5]
    unfold vPS
    ring
  have hD : qexp mD = PowerSeries.X^20*(vPS ℂ*wPS ℂ) := by
    simp only [mD,qexp_sc,qexp_row,Nat.cast_ofNat]
    change (2:PowerSeries ℂ)*(PowerSeries.X^20*rowPS ℂ 3 0 3 5) = _
    rw [hr4]
    unfold vPS
    ring
  have key := main_combination (PowerSeries.X^20) (uPS ℂ*uPS ℂ) (uPS ℂ*(vPS ℂ+wPS ℂ))
    ((vPS ℂ+wPS ℂ)*(vPS ℂ+wPS ℂ)) (vPS ℂ*wPS ℂ) (qexp mA) (qexp mB) (qexp mC) (qexp mD)
    hA hB hC hD
  simp only [mainForm,mP,mT,mR,mH,mL,mM,
    qexp_add,qexp_sub,qexp_mul,qexp_mulAt,qexp_sc,Nat.cast_ofNat]
  linear_combination key

private theorem sturm_bound : SturmBound 156 24=672 := by
  have hp : (156:ℕ).primeFactors={2,3,13} := by
    rw [show (156:ℕ)=2^2*(3*13) by decide,
      Nat.primeFactors_mul (by norm_num : (2:ℕ)^2 ≠ 0)
        (by norm_num : (3*13:ℕ) ≠ 0),
      Nat.primeFactors_pow 2 (by decide : (2:ℕ) ≠ 0),
      Nat.primeFactors_mul (by decide : (3:ℕ) ≠ 0) (by decide : (13:ℕ) ≠ 0),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)]
    decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem main_zero : mainForm=0 := by
  refine sturm_theorem 156 24 (by decide) mainForm ?_
  intro n hn
  rw [sturm_bound] at hn
  change (qexp mainForm).coeff n=0
  rw [qexp_main,G_eq,mul_comm (PowerSeries.X^80),PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum : ij.1+ij.2=n-80 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_F_complex ij.2 (by unfold cutoff; omega),mul_zero]
  · rfl

private theorem series_zero : F (uPS ℂ) (vPS ℂ) (wPS ℂ)=0 := by
  have h : qexp mainForm=0 := by
    rw [main_zero]
    exact UpperHalfPlane.qExpansion_zero 1
  rw [qexp_main,G_eq] at h
  have h' := (mul_eq_zero.mp h).resolve_left
    (pow_ne_zero 80 (PowerSeries.X_ne_zero (R := ℂ)))
  exact (mul_eq_zero.mp h').resolve_left uPS_ne_zero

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

private theorem rscale (m : ℕ) {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) : Realizes q ((m:PowerSeries ℂ)*p) ((m:ℂ)*a) := by
  have h : Realizes q (PowerSeries.C (m:ℂ)*p) ((m:ℂ)*a) := by
    unfold Realizes at *
    apply (hp.mul_left (m:ℂ)).congr_fun
    intro n
    rw [PowerSeries.coeff_C_mul,mul_assoc]
  simpa only [map_natCast] using h

theorem disk_zero (q : ℂ) (hq : ‖q‖<1) :
    F (rowDisk 0 3 0 0 q) (2*rowDisk 1 0 2 5 q) (rowDisk 2 0 1 0 q)=0 := by
  have hx := realizes_row 0 3 0 0 q hq
  have hy := rscale 2 (realizes_row 1 0 2 5 q hq)
  have hz := realizes_row 2 0 1 0 q hq
  have hu := radd hy hz
  have hp := rsub hx hu
  have hv := realizes_mul hy hz
  have ht := radd (realizes_mul (realizes_mul hx hu) hp)
    (realizes_mul hv (radd (rscale 5 hx) hu))
  have hh := radd (radd (realizes_mul hx hx) (realizes_mul hy hy)) (realizes_mul hz hz)
  have hg := rsub (realizes_mul (realizes_mul hp hp) hp) (realizes_mul (rscale 16 hx) hv)
  have hf := rsub (realizes_mul (realizes_mul (rscale 4 hp) ht) ht)
    (realizes_mul (realizes_mul hg hh) hh)
  have hsum : Realizes q (F (uPS ℂ) (vPS ℂ) (wPS ℂ))
      (F (rowDisk 0 3 0 0 q) (2*rowDisk 1 0 2 5 q) (rowDisk 2 0 1 0 q)) := by
    simpa only [F,pp,tt,Degree39Certificate.hh,gg,uPS,vPS,wPS,Nat.cast_ofNat] using hf
  rw [series_zero] at hsum
  have hs : HasSum (fun _ : ℕ => (0:ℂ))
      (F (rowDisk 0 3 0 0 q) (2*rowDisk 1 0 2 5 q) (rowDisk 2 0 1 0 q)) := by
    simpa only [Realizes,map_zero,zero_mul] using hsum
  exact hs.unique hasSum_zero

def H (q : ℝ) (d : ℕ) : ℝ :=
  qPochR (q^d) (q^d)*qPochR (q^(39*d)) (q^(39*d))

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(qPochR x x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private theorem rowDisk_real (a b c s : ℕ) (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowDisk a b c s (q:ℂ) = ((q^s*H q 1^a*H q 2^b*H q 4^c:ℝ):ℂ) := by
  have hd (d : ℕ) (hd : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(qPochR (q^d) (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  unfold rowDisk H
  rw [hd 1 (by decide),hd 39 (by decide),hd 2 (by decide),hd 78 (by decide),hd 4 (by decide),hd 156 (by decide)]
  push_cast
  simp only [mul_pow]
  ring

theorem degree39_product (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    F (H q 2^3) (2*(q^5*H q 1*H q 4^2)) (H q 1^2*H q 4)=0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have he := disk_zero (q:ℂ) hq
  rw [rowDisk_real 0 3 0 0 q h0 h1,rowDisk_real 1 0 2 5 q h0 h1,
    rowDisk_real 2 0 1 0 q h0 h1] at he
  simp only [pow_zero,pow_one,one_mul,mul_one] at he
  simp only [F,tt,gg,hh,pp] at he ⊢
  exact_mod_cast he

end
end RNotes.PartI.Chapter17.Degree39Sturm


