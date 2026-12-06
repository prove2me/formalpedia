-- Prove2me | Definitions.hex_34.hex_54.Def_RNotes_PartI_Chapter17_Degree9Multiplier
-- name    : RNotes_PartI_Chapter17_Degree9Multiplier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:48:58.508156+00:00
-- url     : https://prove2.me/theorems/3454e587-8a43-5839-b059-dac785f6dc0b
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Degree9Multiplier
-- statement:
--   Support module `RNotes.PartI.Chapter17.Degree9Multiplier` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 59 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Degree9Multiplier of the rnote repository at 10f18208.

import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Degree-nine multiplier: four weight-six eta products at level 36.
The finite coefficients through the characteristic-zero Sturm bound
are computed over the integers and checked by the kernel. -/
namespace RNotes.PartI.Chapter17.Degree9Multiplier

open RNotes Complex Filter
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter15.Entry1591Series
  (ep epD epN Realizes realizes_X realizes_mul realizes_pow realizes_epD)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open UpperHalfPlane hiding I
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

private def ex (i : Fin 4) (d : ℕ) : ℕ :=
  if d=1 then ![2,1,0,1] i else
  if d=2 then ![0,0,3,2] i else
  if d=3 then ![2,2,2,2] i else
  if d=4 then ![1,2,0,1] i else
  if d=9 then ![0,1,2,1] i else
  if d=12 then ![2,2,2,2] i else
  if d=18 then ![4,4,1,2] i else
  if d=36 then ![1,0,2,1] i else
  0

private def ss : Fin 4 → ℕ := ![6,5,6,5]
private def er (i : Fin 4) (d : ℕ) : ℤ := (ex i d : ℤ)

private lemma div36 : (36:ℕ).divisors={1,2,3,4,6,9,12,18,36} := by
  decide +kernel

private theorem criterion (i : Fin 4) : EtaQuotientCriterion 36 (er i) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,?_,?_,?_,?_⟩
  · rw [etaQuotientWeight_eq_iff,div36]
    fin_cases i <;> decide +kernel
  · rw [etaInfinityNumerator,div36]
    fin_cases i <;> decide +kernel
  · rw [etaZeroNumerator,div36]
    fin_cases i <;> decide +kernel
  · refine ⟨(![139968,139968,139968,46656] i : ℚ),?_⟩
    fin_cases i <;> norm_num [etaCharacterArgument,div36,er,ex,
      Finset.prod_insert,_root_.zpow_natCast,zpow_ofNat] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold er
    positivity

private abbrev MF := ModularForm (Gamma0Real 36) 6

private def form (i : Fin 4) : MF :=
  (etaQuotientModularCriterion 36 (er i) 6 (criterion i)).choose

private theorem form_eq (i : Fin 4) (τ : ℍ) :
    form i τ = etaQuotient 36 (er i) (τ:ℂ) :=
  (etaQuotientModularCriterion 36 (er i) 6 (criterion i)).choose_spec τ

private def qp (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp (z : ℂ) : qp z = Complex.exp (2*(Real.pi:ℂ)*I*z) := by
  simp [qp,Function.Periodic.qParam]

private lemma qp_norm (z : ℍ) : ‖qp (z:ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

private lemma qp_scale (d : ℕ) (z : ℂ) : qp ((d:ℂ)*z)=qp z^d := by
  rw [qp_exp,qp_exp,← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def phase (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*I*z/12)

private lemma phase24 (z : ℂ) : phase z^24=qp z := by
  rw [qp_exp]
  unfold phase
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=phase z^d*eulerDisk643 (qp z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*I*((d:ℂ)*z)/12)=phase z^d := by
    unfold phase
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=qp z^d := by
    rw [← qp_scale]
    simp [EtaProductPhase.q,qp_exp]
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq]
  rfl

private def rowDisk (i : Fin 4) (q : ℂ) : ℂ :=
  q^(ss i) *
    eulerDisk643 (q^1)^(ex i 1) *
    eulerDisk643 (q^2)^(ex i 2) *
    eulerDisk643 (q^3)^(ex i 3) *
    eulerDisk643 (q^4)^(ex i 4) *
    eulerDisk643 (q^9)^(ex i 9) *
    eulerDisk643 (q^12)^(ex i 12) *
    eulerDisk643 (q^18)^(ex i 18) *
    eulerDisk643 (q^36)^(ex i 36)

private theorem form_apply (i : Fin 4) (τ : ℍ) :
    form i τ = rowDisk i (qp (τ:ℂ)) := by
  rw [form_eq]
  unfold etaQuotient rowDisk
  rw [div36]
  fin_cases i <;> norm_num [er,ex,ss,Finset.prod_insert,
    _root_.zpow_natCast,zpow_ofNat,eta_scale,← phase24] <;> ring

def cutoff : ℕ := 36
def count (d : ℕ) : ℕ := cutoff/d+1

private def rowPS (R : Type*) [CommRing R] (i : Fin 4) : PowerSeries R :=
  PowerSeries.X^(ss i) *
    (epD R 1 (by decide))^(ex i 1) *
    (epD R 2 (by decide))^(ex i 2) *
    (epD R 3 (by decide))^(ex i 3) *
    (epD R 4 (by decide))^(ex i 4) *
    (epD R 9 (by decide))^(ex i 9) *
    (epD R 12 (by decide))^(ex i 12) *
    (epD R 18 (by decide))^(ex i 18) *
    (epD R 36 (by decide))^(ex i 36)

private def rowFinitePS (i : Fin 4) : PowerSeries ℤ :=
  PowerSeries.X^(ss i) *
    (epN ℤ 1 (count 1))^(ex i 1) *
    (epN ℤ 2 (count 2))^(ex i 2) *
    (epN ℤ 3 (count 3))^(ex i 3) *
    (epN ℤ 4 (count 4))^(ex i 4) *
    (epN ℤ 9 (count 9))^(ex i 9) *
    (epN ℤ 12 (count 12))^(ex i 12) *
    (epN ℤ 18 (count 18))^(ex i 18) *
    (epN ℤ 36 (count 36))^(ex i 36)

def Agrees {R : Type*} [CommRing R] (p q : PowerSeries R) : Prop :=
  ∀ n ≤ cutoff, p.coeff n = q.coeff n

theorem agrees_refl {R : Type*} [CommRing R] (p : PowerSeries R) : Agrees p p :=
  fun _ _ => rfl

theorem agrees_mul {R : Type*} [CommRing R] {p p' q q' : PowerSeries R}
    (hp : Agrees p p') (hq : Agrees q q') : Agrees (p*q) (p'*q') := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1+t.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [hp _ (by omega),hq _ (by omega)]

theorem agrees_pow {R : Type*} [CommRing R] {p q : PowerSeries R}
    (hp : Agrees p q) (a : ℕ) : Agrees (p^a) (q^a) := by
  induction a with
  | zero => simpa only [pow_zero] using agrees_refl (1 : PowerSeries R)
  | succ a ih => simpa only [pow_succ] using agrees_mul ih hp

private theorem epN_eq_expand (R : Type*) [CommRing R] (d N : ℕ) (hd : d ≠ 0) :
    epN R d N = PowerSeries.expand d hd
      (∏ k ∈ Finset.range N, (1-PowerSeries.X^(k+1))) := by
  simp [epN,map_prod,map_sub,map_pow,PowerSeries.expand_X,← pow_mul]

theorem epD_agrees (d : ℕ) (hd : d ≠ 0) :
    Agrees (epD ℤ d hd) (epN ℤ d (count d)) := by
  intro n hn
  rw [epN_eq_expand ℤ d (count d) hd,epD,
    PowerSeries.coeff_expand,PowerSeries.coeff_expand]
  split_ifs with h
  · unfold ep
    apply RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    unfold count
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn)
  · rfl

private theorem row_agrees (i : Fin 4) : Agrees (rowPS ℤ i) (rowFinitePS i) := by
  unfold rowPS rowFinitePS
  exact agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _)) (agrees_pow (epD_agrees 2 (by decide)) _)) (agrees_pow (epD_agrees 3 (by decide)) _)) (agrees_pow (epD_agrees 4 (by decide)) _)) (agrees_pow (epD_agrees 9 (by decide)) _)) (agrees_pow (epD_agrees 12 (by decide)) _)) (agrees_pow (epD_agrees 18 (by decide)) _)) (agrees_pow (epD_agrees 36 (by decide)) _)

def seed (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

def step (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

theorem seed_rep (m : ℕ) : Rep (seed m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

theorem step_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step a d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  rw [step,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs : (List.replicate d (0 : ℤ) ++ a)[n]? =
        some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),List.length_replicate]
      exact ha (n-d) ((Nat.sub_le n d).trans hn)
    rw [hs]
    simp [mul_sub,PowerSeries.coeff_mul_X_pow',hd]
  · have hlt := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0 : ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp [mul_sub,PowerSeries.coeff_mul_X_pow',hd]

def repeatStep (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | n+1,v => step (repeatStep d n v) d

theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step_rep _ _ d ih

def block (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block d r N v)

theorem block_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block,epN] using h
  | succ N ih =>
    simpa only [block,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

private def rowVec (i : Fin 4) : List ℤ :=
  block 36 (ex i 36) (count 36) (block 18 (ex i 18) (count 18) (block 12 (ex i 12) (count 12) (block 9 (ex i 9) (count 9) (block 4 (ex i 4) (count 4) (block 3 (ex i 3) (count 3) (block 2 (ex i 2) (count 2) (block 1 (ex i 1) (count 1) (seed (ss i)))))))))

private theorem rowVec_rep (i : Fin 4) : Rep (rowVec i) (rowPS ℤ i) := by
  have h : Rep (rowVec i) (rowFinitePS i) := by
    unfold rowVec rowFinitePS
    exact block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (seed_rep _))))))))
  intro n hn
  rw [h n hn,row_agrees i n hn]

private def vecData (i : Fin 4) : List ℤ :=
  ![[0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 4, 6, -6, 0, -11, 0, 4, 0, 9, -2, 21, 0, -20, -24, 4, 8, 21, 0, -28, -24, 6, 50, 12, 0, 8, 12, -54],
    [0, 0, 0, 0, 0, 1, -1, -1, -2, 0, 5, 1, 6, -6, -4, 0, -4, 2, -9, 5, 6, 0, 2, -4, -4, 28, 24, 0, -44, -29, -6, 13, 24, 0, -17, -34, 54],
    [0, 0, 0, 0, 0, 0, 1, 0, -3, -2, 0, 6, 4, 0, 3, -10, 0, 0, -9, 0, -9, 22, 0, -24, 16, 0, 27, 42, 0, -24, -66, 0, 36, -50, 0, 12, -36],
    [0, 0, 0, 0, 0, 1, -1, -3, 0, 2, 9, 1, -4, -6, -18, 10, 0, 2, 9, 3, 36, -22, -18, -4, -16, 36, 18, -42, -72, -29, 66, 63, 0, 50, -9, -34, 36]] i

private theorem rowVec_eq (i : Fin 4) : rowVec i = vecData i := by
  fin_cases i <;> decide +kernel

private theorem row_coeff (i : Fin 4) (n : ℕ) (hn : n ≤ cutoff) :
    ((vecData i)[n]?).getD 0 = (rowPS ℤ i).coeff n := by
  have h := rowVec_rep i n hn
  rw [rowVec_eq i] at h
  rw [h] <;> rfl

private theorem small_coeff_int (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℤ 0+rowPS ℤ 1-rowPS ℤ 2-rowPS ℤ 3).coeff n=0 := by
  simp only [map_add,map_sub,← row_coeff 0 n hn,← row_coeff 1 n hn,
    ← row_coeff 2 n hn,← row_coeff 3 n hn]
  unfold cutoff at hn
  interval_cases n <;> decide +kernel

private theorem row_map (i : Fin 4) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i) = rowPS ℂ i := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private theorem small_coeff (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 0+rowPS ℂ 1-rowPS ℂ 2-rowPS ℂ 3).coeff n=0 := by
  have he : PowerSeries.map (Int.castRingHom ℂ)
      (rowPS ℤ 0+rowPS ℤ 1-rowPS ℤ 2-rowPS ℤ 3) =
      rowPS ℂ 0+rowPS ℂ 1-rowPS ℂ 2-rowPS ℂ 3 := by
    simp [row_map]
  rw [← he,PowerSeries.coeff_map,small_coeff_int n hn]
  exact map_zero _

private theorem realizes_row (i : Fin 4) (q : ℂ) (hq : ‖q‖<1) :
    Realizes q (rowPS ℂ i) (rowDisk i q) := by
  unfold rowPS rowDisk
  exact realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q (ss i)) (realizes_pow (realizes_epD q hq 1 (by decide)) (ex i 1))) (realizes_pow (realizes_epD q hq 2 (by decide)) (ex i 2))) (realizes_pow (realizes_epD q hq 3 (by decide)) (ex i 3))) (realizes_pow (realizes_epD q hq 4 (by decide)) (ex i 4))) (realizes_pow (realizes_epD q hq 9 (by decide)) (ex i 9))) (realizes_pow (realizes_epD q hq 12
      (by decide)) (ex i 12))) (realizes_pow (realizes_epD q hq 18 (by decide)) (ex i 18))) (realizes_pow (realizes_epD q hq 36 (by decide)) (ex i 36))

private def qexp (f : MF) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)

private theorem qexp_row (i : Fin 4) : qexp (form i) = rowPS ℂ i := by
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := MF) (f := form i) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 36)
    (fun τ => by
      have h := realizes_row i (qp (τ:ℂ)) (qp_norm τ)
      rw [← form_apply i τ] at h
      simpa only [Realizes,qp,smul_eq_mul] using h) n).symm

private theorem qexp_add (f g : MF) : qexp (f+g)=qexp f+qexp g :=
  ModularForm.qExpansion_add (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 36) f g

private theorem qexp_sub (f g : MF) : qexp (f-g)=qexp f-qexp g :=
  ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 36) f g

private theorem bound36 : SturmBound 36 6=36 := by
  have hp : (36:ℕ).primeFactors={2,3} := by
    have h2 : ((2:ℕ)^2).primeFactors=(2:ℕ).primeFactors := by
      first | (apply Nat.primeFactors_pow <;> decide) | decide +kernel
    have h3 : ((3:ℕ)^2).primeFactors=(3:ℕ).primeFactors := by
      first | (apply Nat.primeFactors_pow <;> decide) | decide +kernel
    rw [show (36:ℕ)=2^2*3^2 by decide,
      Nat.primeFactors_mul (by decide : (2:ℕ)^2 ≠ 0)
        (by decide : (3:ℕ)^2 ≠ 0),h2,h3,
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)] <;> decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem main_zero : form 0+form 1-form 2-form 3=0 := by
  refine sturm_theorem 36 6 (by decide) _ ?_
  intro n hn
  rw [bound36] at hn
  change (qexp (form 0+form 1-form 2-form 3)).coeff n=0
  simp only [qexp_add,qexp_sub,qexp_row]
  exact small_coeff n hn

private theorem disk_identity (q : ℂ) (hq : ‖q‖<1) (hq0 : q≠0) :
    rowDisk 0 q+rowDisk 1 q-rowDisk 2 q-rowDisk 3 q=0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := congrArg (fun g : MF => g z) main_zero
  change form 0 z+form 1 z-form 2 z-form 3 z=0 at h
  rw [form_apply 0 z,form_apply 1 z,form_apply 2 z,form_apply 3 z,hz] at h
  exact h

abbrev E (q : ℝ) : ℝ := qPochR q q

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(E x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private def rowReal (i : Fin 4) (q : ℝ) : ℝ :=
  q^(ss i) *
    E (q^1)^(ex i 1) *
    E (q^2)^(ex i 2) *
    E (q^3)^(ex i 3) *
    E (q^4)^(ex i 4) *
    E (q^9)^(ex i 9) *
    E (q^12)^(ex i 12) *
    E (q^18)^(ex i 18) *
    E (q^36)^(ex i 36)

private theorem rowDisk_real (i : Fin 4) (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowDisk i (q:ℂ) = (rowReal i q:ℂ) := by
  have hd (d : ℕ) (hn : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(E (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hn)
  unfold rowDisk rowReal
  rw [hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),hd 9 (by decide),hd 12 (by decide),hd 18 (by decide),hd 36 (by decide)]
  push_cast <;> rfl

private theorem real_identity (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowReal 0 q+rowReal 1 q-rowReal 2 q-rowReal 3 q=0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hq0 : (q:ℂ)≠0 := by exact_mod_cast h0.ne'
  have h := disk_identity (q:ℂ) hq hq0
  rw [rowDisk_real 0 q h0 h1,rowDisk_real 1 q h0 h1,
    rowDisk_real 2 q h0 h1,rowDisk_real 3 q h0 h1] at h
  exact_mod_cast h

/-- The denominator-cleared theta-ratio identity. -/
theorem degree9_cleared (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    q*(E q)^2*E (q^4)*E (q^36)*(E (q^18))^3+
    E q*E (q^9)*(E (q^4))^2*(E (q^18))^3-
    q*(E (q^9))^2*(E (q^36))^2*(E (q^2))^3-
    E q*E (q^4)*E (q^9)*E (q^36)*(E (q^2))^2*E (q^18)=0 := by
  have h := real_identity q h0 h1
  change q^6 * E (q^1)^2 * E (q^2)^0 * E (q^3)^2 * E (q^4)^1 *
      E (q^9)^0 * E (q^12)^2 * E (q^18)^4 * E (q^36)^1 +
    q^5 * E (q^1)^1 * E (q^2)^0 * E (q^3)^2 * E (q^4)^2 *
      E (q^9)^1 * E (q^12)^2 * E (q^18)^4 * E (q^36)^0 -
    q^6 * E (q^1)^0 * E (q^2)^3 * E (q^3)^2 * E (q^4)^0 *
      E (q^9)^2 * E (q^12)^2 * E (q^18)^1 * E (q^36)^2 -
    q^5 * E (q^1)^1 * E (q^2)^2 * E (q^3)^2 * E (q^4)^1 *
      E (q^9)^1 * E (q^12)^2 * E (q^18)^2 * E (q^36)^1 = 0 at h
  simp only [pow_zero, pow_one, mul_one, one_mul] at h
  let J := q^5*(E (q^3))^2*(E (q^12))^2*E (q^18)
  have hE (d : ℕ) (hd : d≠0) : E (q^d)≠0 :=
    RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 d hd
  have hJ : J≠0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 5 h0.ne') (pow_ne_zero 2 (hE 3 (by decide))))
    (pow_ne_zero 2 (hE 12 (by decide)))) (hE 18 (by decide))
  have hh : J*(q*(E q)^2*E (q^4)*E (q^36)*(E (q^18))^3+
      E q*E (q^9)*(E (q^4))^2*(E (q^18))^3-
      q*(E (q^9))^2*(E (q^36))^2*(E (q^2))^3-
      E q*E (q^4)*E (q^9)*E (q^36)*(E (q^2))^2*E (q^18))=0 := by
    dsimp only [J]
    linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left hJ

end
end RNotes.PartI.Chapter17.Degree9Multiplier


