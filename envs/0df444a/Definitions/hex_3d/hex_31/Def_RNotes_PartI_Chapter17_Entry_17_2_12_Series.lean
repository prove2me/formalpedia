-- Prove2me | Definitions.hex_3d.hex_31.Def_RNotes_PartI_Chapter17_Entry_17_2_12_Series
-- name    : RNotes_PartI_Chapter17_Entry_17_2_12_Series
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:52:04.749386+00:00
-- url     : https://prove2.me/theorems/3d3189f7-70f5-5c8f-a1c9-72c6df71a965
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_12_Series
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_12_Series` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 71 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_12_Series of the rnote repository at 10f18208.

import Definitions.hex_bf.hex_87.Def_RNotes_PartI_Chapter17_Entry_17_2_12_EvenEta
import Definitions.hex_67.hex_f7.Def_RNotes_PartI_Chapter02_ModularM57
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
The even/odd square identity has weight 12. A certificate through
degree 48 suffices for the squared residual. All finite operations
below are on integer vectors, with a coefficient semantics proof.
-/

namespace RNotes.PartI.Chapter17.M57Squared

open RNotes.PartI.Chapter02.ModularM57
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter17.M57EvenEta
open UpperHalfPlane Filter Set
open scoped MatrixGroups ModularForm BigOperators Topology

noncomputable section

def cutoff : ℕ := 48
def count (d : ℕ) : ℕ := cutoff/d+1

def ep (R : Type*) [CommRing R] : PowerSeries R :=
  RNotesQseries.PartIV.Ch19.qPochInfPS R

def epD (R : Type*) [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    PowerSeries R := PowerSeries.expand d hd (ep R)

def epN (R : Type*) [CommRing R] (d N : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.range N, (1-PowerSeries.X^(d*(k+1)))

def rowPS (R : Type*) [CommRing R] (i : Fin 7) : PowerSeries R :=
  PowerSeries.X^(shift (row i)) *
    (epD R 1 (by decide))^(r1 (row i)) *
    (epD R 5 (by decide))^(r5 (row i)) *
    (epD R 7 (by decide))^(r7 (row i)) *
    (epD R 35 (by decide))^(r35 (row i))

def rowFinitePS (i : Fin 7) : PowerSeries ℤ :=
  PowerSeries.X^(shift (row i)) *
    (epN ℤ 1 (count 1))^(r1 (row i)) *
    (epN ℤ 5 (count 5))^(r5 (row i)) *
    (epN ℤ 7 (count 7))^(r7 (row i)) *
    (epN ℤ 35 (count 35))^(r35 (row i))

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

theorem row_agrees (i : Fin 7) : Agrees (rowPS ℤ i) (rowFinitePS i) := by
  unfold rowPS rowFinitePS
  exact agrees_mul
    (agrees_mul
      (agrees_mul
        (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _))
        (agrees_pow (epD_agrees 5 (by decide)) _))
      (agrees_pow (epD_agrees 7 (by decide)) _))
    (agrees_pow (epD_agrees 35 (by decide)) _)

/-! ## Integer computation with a proof of the vector semantics. -/

def seed48 (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

def step48 (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

theorem seed48_rep (m : ℕ) : Rep (seed48 m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed48,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

theorem step48_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step48 a d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  rw [step48,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs : (List.replicate d (0 : ℤ) ++ a)[n]? =
        some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),List.length_replicate]
      exact ha (n-d) ((Nat.sub_le n d).trans hn)
    rw [hs]
    simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_pos hd]
  · have hlt := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0 : ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_neg hd]

def repeatStep (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | n+1,v => step48 (repeatStep d n v) d

theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step48_rep _ _ d ih

def block48 (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block48 d r N v)

theorem block48_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block48 d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block48,epN] using h
  | succ N ih =>
    simpa only [block48,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

def vec48 (i : Fin 7) : List ℤ :=
  block48 35 (r35 (row i)) (count 35)
    (block48 7 (r7 (row i)) (count 7)
      (block48 5 (r5 (row i)) (count 5)
        (block48 1 (r1 (row i)) (count 1) (seed48 (shift (row i))))))

theorem vec48_rep (i : Fin 7) : Rep (vec48 i) (rowFinitePS i) := by
  unfold vec48 rowFinitePS
  exact block48_rep _ _ _ _ _
    (block48_rep _ _ _ _ _
      (block48_rep _ _ _ _ _
        (block48_rep _ _ _ _ _ (seed48_rep _))))

def table48 : Fin 7 → List ℤ :=
  ![[0,0,0,1,-5,5,10,-15,-11,20,-1,-30,50,34,-30,-94,-20,44,-15,105,166,60,-269,-130,-265,90,170,116,420,-5,-30,-230,55,-709,255,-375,110,355,207,1045,-1046,-300,120,1265,-865,1539,-1050,-1011,-1395],
    [0,0,0,0,0,0,1,-3,0,5,0,-3,2,-3,-6,0,-6,21,9,-6,0,12,-15,-27,-38,0,33,-17,84,45,25,-30,-54,-89,51,-75,-62,66,-30,127,0,42,-25,111,-78,125,-84,108,-108],
    [0,0,0,0,0,0,0,0,0,1,-1,-1,0,0,0,1,-3,5,5,-2,1,-1,-5,-5,-7,-5,10,-5,5,6,20,2,-10,-10,7,-5,3,5,-5,16,-21,0,-10,0,-41,-1,4,35,-5],
    [0,0,0,1,0,0,0,0,-6,0,-6,0,0,9,0,36,0,9,10,0,-54,0,-54,-30,10,-60,0,81,0,-60,180,-30,90,11,90,0,180,-270,42,100,-66,-270,0,0,-300,-241,-300,99,-70],
    [0,0,0,0,1,-1,-1,0,0,-4,5,1,5,5,0,-5,9,-25,-25,9,-15,0,25,35,25,55,-59,40,0,-51,-88,26,-30,-20,-56,0,99,-85,45,12,232,-2,0,-150,278,-160,-62,100,115],
    [0,0,0,0,0,0,0,0,1,-5,5,10,-15,-7,0,19,10,-10,4,-20,-28,0,34,7,65,-24,-40,7,-49,10,-77,-20,81,147,45,49,-140,-17,-77,-255,153,50,49,-34,160,-18,120,-47,21],
    [0,0,0,0,0,0,0,0,0,1,-6,9,10,-30,0,11,42,0,-70,18,-54,49,90,0,-22,-60,0,-110,0,81,180,-78,0,130,-198,0,-182,-30,90,121,84,0,0,210,-6,-216,-156,-330,350]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vec48_eq (i : Fin 7) : vec48 i=table48 i := by
  fin_cases i <;> decide +kernel

def coeff48 (i : Fin 7) (n : ℕ) : ℤ := ((table48 i)[n]?).getD 0

theorem rowPS_coeff_int (i : Fin 7) (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℤ i).coeff n = coeff48 i n := by
  have h := vec48_rep i n hn
  rw [vec48_eq] at h
  rw [row_agrees i n hn]
  exact (congrArg (fun x : Option ℤ => x.getD 0) h).symm

private theorem rowPS_map (i : Fin 7) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i) = rowPS ℂ i := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

theorem rowPS_coeff_complex (i : Fin 7) (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ i).coeff n = (coeff48 i n : ℂ) := by
  rw [← rowPS_map,PowerSeries.coeff_map,rowPS_coeff_int i n hn] <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table48_zero (n : Fin (cutoff+1)) :
    ∑ i : Fin 7, (row i).c*coeff48 i n.val = 0 := by
  change Fin 49 at n
  fin_cases n <;> decide +kernel

/-! ## Realization of the actual analytic Euler series. -/

def Realizes (q : ℂ) (p : PowerSeries ℂ) (v : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) v

private theorem realizes_X (q : ℂ) (s : ℕ) :
    Realizes q (PowerSeries.X^s) (q^s) := by
  unfold Realizes
  have h : HasSum (fun n : ℕ => if n=s then q^s else 0) (q^s) :=
    hasSum_ite_eq s (q^s)
  apply h.congr_fun
  intro n
  by_cases hns : n=s
  · subst n
    simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow,hns]

private theorem realizes_mul {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) :
    Realizes q (p*r) (a*b) :=
  hasSum_coeff_mul643 p r q a b hp hr

private theorem realizes_pow {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) (s : ℕ) : Realizes q (p^s) (a^s) := by
  induction s with
  | zero => simpa using realizes_X q 0
  | succ s ih => simpa only [pow_succ] using realizes_mul ih hp

private theorem realizes_epD (q : ℂ) (hq : ‖q‖ < 1)
    (d : ℕ) (hd : d ≠ 0) :
    Realizes q (epD ℂ d hd) (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hd
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  have hi : Function.Injective (fun n : ℕ => d*n) := by
    intro a b hab
    exact mul_left_cancel₀ hd hab
  let fn : ℕ → ℂ := fun n => (ep ℂ).coeff n*(q^d)^n
  have hf : HasSum fn (eulerDisk643 (q^d)) := h
  have he : HasSum (Function.extend (fun n : ℕ => d*n) fn 0)
      (eulerDisk643 (q^d)) := (hasSum_extend_zero hi).2 hf
  unfold Realizes
  refine he.congr_fun ?_
  intro n
  rw [epD,PowerSeries.coeff_expand]
  by_cases hn : d ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [if_pos (dvd_mul_right d k), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      hi.extend_apply]
    simp [fn,pow_mul]
  · rw [if_neg hn,zero_mul]
    have hnr : n ∉ Set.range (fun k : ℕ => d*k) := by
      rintro ⟨k,rfl⟩
      exact hn (dvd_mul_right d k)
    rw [Function.extend_apply' _ _ _ hnr] <;> rfl

def qnome (τ : ℍ) : ℂ := Function.Periodic.qParam 1 (τ : ℂ)

private theorem qnome_lt (τ : ℍ) : ‖qnome τ‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) τ.im_pos

private theorem eta_pow_q (d r : ℕ) (τ : ℍ) :
    ModularForm.eta ((d : ℂ)*(τ : ℂ))^r =
      Complex.exp ((Real.pi : ℂ)*Complex.I*(τ : ℂ)/12 * ((d*r : ℕ) : ℂ)) *
        eulerDisk643 ((qnome τ)^d)^r := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct,
    RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct,mul_pow,
    ← Complex.exp_nat_mul]
  have hq : RNotes.PartIII.Chapter06.EtaProductPhase.q ((d : ℂ)*(τ : ℂ)) =
      (qnome τ)^d := by
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.q qnome Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    norm_num <;> ring
  rw [hq]
  change Complex.exp ((r : ℂ)*((Real.pi : ℂ)*Complex.I*((d : ℂ)*(τ : ℂ))/12)) *
      eulerDisk643 ((qnome τ)^d)^r = _
  have he : (r : ℂ)*((Real.pi : ℂ)*Complex.I*((d : ℂ)*(τ : ℂ))/12) =
      (Real.pi : ℂ)*Complex.I*(τ : ℂ)/12*((d*r : ℕ) : ℂ) := by
    push_cast <;> ring
  rw [he]

def rowDisk (i : Fin 7) (q : ℂ) : ℂ :=
  q^(shift (row i))*eulerDisk643 q^(r1 (row i))*
    eulerDisk643 (q^5)^(r5 (row i))*
    eulerDisk643 (q^7)^(r7 (row i))*
    eulerDisk643 (q^35)^(r35 (row i))

private theorem row_exponent (i : Fin 7) :
    1*r1 (row i)+5*r5 (row i)+7*r7 (row i)+35*r35 (row i) =
      24*shift (row i) := by
  fin_cases i <;> decide

theorem etaMonomial_eq_disk (i : Fin 7) (τ : ℍ) :
    etaMonomial i τ = rowDisk i (qnome τ) := by
  have h1 := eta_pow_q 1 (r1 (row i)) τ
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  have h5 := eta_pow_q 5 (r5 (row i)) τ
  have h7 := eta_pow_q 7 (r7 (row i)) τ
  have h35 := eta_pow_q 35 (r35 (row i)) τ
  simp only [Nat.cast_ofNat] at h5 h7 h35
  unfold etaMonomial rowDisk
  rw [h1,h5,h7,h35]
  let z : ℂ := (Real.pi : ℂ)*Complex.I*(τ : ℂ)/12
  have he : Complex.exp (z*(r1 (row i) : ℂ)) *
      Complex.exp (z*((5*r5 (row i) : ℕ) : ℂ)) *
      Complex.exp (z*((7*r7 (row i) : ℕ) : ℂ)) *
      Complex.exp (z*((35*r35 (row i) : ℕ) : ℂ)) =
      qnome τ ^ shift (row i) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    unfold qnome Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    have hnat : r1 (row i)+5*r5 (row i)+7*r7 (row i)+35*r35 (row i) =
        24*shift (row i) := by
      simpa only [one_mul] using row_exponent i
    have hh : ((r1 (row i) : ℕ) : ℂ)+
        5*(r5 (row i) : ℂ)+7*(r7 (row i) : ℂ)+35*(r35 (row i) : ℂ) =
        24*(shift (row i) : ℂ) := by
      exact_mod_cast hnat
    dsimp [z]
    push_cast
    linear_combination ((Real.pi : ℂ)*Complex.I*(τ : ℂ)/12)*hh
  -- Group the exponential prefactors before applying the exact integer
  -- equality; no fractional q-power on the complex disk is used.
  calc
    _ = (Complex.exp (z*(r1 (row i) : ℂ)) *
      Complex.exp (z*((5*r5 (row i) : ℕ) : ℂ)) *
      Complex.exp (z*((7*r7 (row i) : ℕ) : ℂ)) *
      Complex.exp (z*((35*r35 (row i) : ℕ) : ℂ))) *
        eulerDisk643 (qnome τ)^(r1 (row i)) *
        eulerDisk643 (qnome τ^5)^(r5 (row i)) *
        eulerDisk643 (qnome τ^7)^(r7 (row i)) *
        eulerDisk643 (qnome τ^35)^(r35 (row i)) := by
      dsimp [z]
      push_cast
      ring
    _ = _ := by rw [he]

theorem realizes_row (i : Fin 7) (τ : ℍ) :
    Realizes (qnome τ) (rowPS ℂ i) (etaMonomial i τ) := by
  rw [etaMonomial_eq_disk]
  unfold rowPS rowDisk
  have h := qnome_lt τ
  have h1 := realizes_pow (realizes_epD (qnome τ) h 1 (by decide)) (r1 (row i))
  have h5 := realizes_pow (realizes_epD (qnome τ) h 5 (by decide)) (r5 (row i))
  have h7 := realizes_pow (realizes_epD (qnome τ) h 7 (by decide)) (r7 (row i))
  have h35 := realizes_pow (realizes_epD (qnome τ) h 35 (by decide)) (r35 (row i))
  simpa only [pow_one] using
    realizes_mul (realizes_mul (realizes_mul (realizes_mul
      (realizes_X (qnome τ) (shift (row i))) h1) h5) h7) h35

/-! ## Squaring the parity split. -/

def ce (i : Fin 7) : ℤ :=
  if r1 (row i)%2=0 then (row i).c else 0

def co (i : Fin 7) : ℤ :=
  if r1 (row i)%2=0 then 0 else (row i).c

def sameParity (i j : Fin 7) : Prop := r1 (row i)%2=r1 (row j)%2

instance (i j : Fin 7) : Decidable (sameParity i j) := by
  unfold sameParity
  infer_instance

def pc (i j : Fin 7) : ℤ := ce i*ce j-co i*co j

theorem ce_co (i : Fin 7) : ce i+co i=(row i).c := by
  unfold ce co
  split_ifs <;> simp

private theorem pc_zero (i j : Fin 7) (h : ¬ sameParity i j) :
    pc i j=0 := by
  have hc : ∀ u v : Fin 7, ¬ sameParity u v → pc u v=0 := by
    decide +kernel
  exact hc i j h

def aa (i j : Fin 7) : ℕ := (r1 (row i)+r1 (row j))/2
def bb (i j : Fin 7) : ℕ := (r5 (row i)+r5 (row j))/2
def cc (i j : Fin 7) : ℕ := (r7 (row i)+r7 (row j))/2
def dd (i j : Fin 7) : ℕ := (r35 (row i)+r35 (row j))/2

set_option maxHeartbeats 0 in
theorem pair_arithmetic : ∀ i j : Fin 7, sameParity i j →
    aa i j+bb i j+cc i j+dd i j=12 ∧
    12 ∣ aa i j+5*bb i j+7*cc i j+35*dd i j ∧
    2*aa i j=r1 (row i)+r1 (row j) ∧
    2*bb i j=r5 (row i)+r5 (row j) ∧
    2*cc i j=r7 (row i)+r7 (row j) ∧
    2*dd i j=r35 (row i)+r35 (row j) := by
  decide +kernel

def pairForm (i j : Fin 7) : ModularForm (Gamma0Real 35) 12 :=
  if h : sameParity i j then
    evenModularForm (aa i j) (bb i j) (cc i j) (dd i j)
      (pair_arithmetic i j h).1 (pair_arithmetic i j h).2.1
  else 0

theorem pairForm_apply (i j : Fin 7) (h : sameParity i j) (τ : ℍ) :
    pairForm i j τ = etaMonomial i τ*etaMonomial j τ := by
  rw [pairForm,dif_pos h,evenModularForm_apply]
  obtain ⟨_,_,ha,hb,hc,hd⟩ := pair_arithmetic i j h
  simp only [evenMonomial,ha,hb,hc,hd,pow_add,etaMonomial]
  ring

theorem pair_qExpansion (i j : Fin 7) (h : sameParity i j) :
    UpperHalfPlane.qExpansion 1 (pairForm i j : ℍ → ℂ) =
      rowPS ℂ i*rowPS ℂ j := by
  apply PowerSeries.ext
  intro n
  have hs : ∀ τ : ℍ, HasSum
      (fun k : ℕ => (rowPS ℂ i*rowPS ℂ j).coeff k •
        Function.Periodic.qParam 1 (τ : ℂ)^k) (pairForm i j τ) := by
    intro τ
    rw [pairForm_apply i j h τ]
    simpa only [qnome,smul_eq_mul] using
      (show HasSum (fun k : ℕ => (rowPS ℂ i*rowPS ℂ j).coeff k*qnome τ^k)
        (etaMonomial i τ*etaMonomial j τ) from
          realizes_mul (realizes_row i τ) (realizes_row j τ))
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := ModularForm (Gamma0Real 35) 12)
    (f := pairForm i j) (by norm_num : (0 : ℝ)<1)
    (gamma0_one_mem_strictPeriods 35) hs n).symm

def evenPS : PowerSeries ℂ :=
  ∑ i : Fin 7, PowerSeries.C (ce i : ℂ)*rowPS ℂ i

def oddPS : PowerSeries ℂ :=
  ∑ i : Fin 7, PowerSeries.C (co i : ℂ)*rowPS ℂ i

theorem parity_sum :
    evenPS+oddPS = ∑ i : Fin 7, PowerSeries.C ((row i).c : ℂ)*rowPS ℂ i := by
  unfold evenPS oddPS
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← add_mul,← map_add,← Int.cast_add,ce_co]

theorem parity_sum_coeff_zero (n : ℕ) (hn : n ≤ cutoff) :
    (evenPS+oddPS).coeff n=0 := by
  rw [parity_sum]
  simp only [map_sum,PowerSeries.coeff_C_mul,rowPS_coeff_complex _ n hn]
  exact_mod_cast table48_zero ⟨n,Nat.lt_succ_of_le hn⟩

theorem parity_diff_nonzero : evenPS-oddPS ≠ 0 := by
  intro h
  have he := congrArg (fun p : PowerSeries ℂ => p.coeff 3) h
  have hn : (3 : ℕ) ≤ cutoff := by decide
  simp only [evenPS,oddPS,map_sub,map_sum,PowerSeries.coeff_C_mul,
    rowPS_coeff_complex _ 3 hn,map_zero] at he
  norm_num [Fin.sum_univ_succ,ce,co,coeff48,table48,row,r1] at he

def sqPS : PowerSeries ℂ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    PowerSeries.C (pc i j : ℂ)*(rowPS ℂ i*rowPS ℂ j)

theorem sqPS_eq : sqPS = evenPS^2-oddPS^2 := by
  unfold sqPS evenPS oddPS
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [pc,Int.cast_sub,Int.cast_mul,map_sub,map_mul]
  ring

theorem sqPS_coeff_zero (n : ℕ) (hn : n ≤ cutoff) : sqPS.coeff n=0 := by
  rw [sqPS_eq,show evenPS^2-oddPS^2=(evenPS+oddPS)*(evenPS-oddPS) by ring,
    PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have h : p.1+p.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [parity_sum_coeff_zero p.1 (by omega),zero_mul]

def sqForm : ModularForm (Gamma0Real 35) 12 :=
  ∑ i : Fin 7, ∑ j : Fin 7, (pc i j : ℂ) • pairForm i j

theorem sqForm_qExpansion :
    UpperHalfPlane.qExpansion 1 (sqForm : ℍ → ℂ)=sqPS := by
  let H := ModularForm.qExpansionAddHom (Γ := Gamma0Real 35)
    (by norm_num : (0 : ℝ)<1) (gamma0_one_mem_strictPeriods 35) 12
  change H sqForm=sqPS
  unfold sqForm sqPS
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : sameParity i j
  · change UpperHalfPlane.qExpansion 1 ((pc i j : ℂ) • pairForm i j : ModularForm (Gamma0Real 35) 12) = _
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul (by norm_num : (0 : ℝ)<1)
        (gamma0_one_mem_strictPeriods 35) (pc i j : ℂ) (pairForm i j),
      pair_qExpansion i j h]
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_smul,PowerSeries.coeff_C_mul] <;> rfl
  · rw [pc_zero i j h]
    simp [map_zero]

theorem sqForm_zero : sqForm=0 := by
  refine sturm_theorem 35 12 (by decide) sqForm ?_
  intro n hn
  change (UpperHalfPlane.qExpansion 1 (sqForm : ℍ → ℂ)).coeff n=0
  rw [sqForm_qExpansion]
  apply sqPS_coeff_zero n
  simpa [SturmBound,Gamma0_index_35,cutoff] using hn

theorem parity_sum_zero : evenPS+oddPS=0 := by
  have h : sqPS=0 := by
    rw [← sqForm_qExpansion,sqForm_zero]
    simpa using UpperHalfPlane.qExpansion_zero (1 : ℝ)
  have hm : (evenPS+oddPS)*(evenPS-oddPS)=0 := by
    rw [sqPS_eq] at h
    calc
      _ = evenPS^2-oddPS^2 := by ring
      _ = 0 := h
  exact (mul_eq_zero.mp hm).resolve_right parity_diff_nonzero

/-- The analytic level-35 identity. The sign was selected in the
integral domain of formal power series, not by assuming eta positivity. -/
theorem etaM57_zero (τ : ℍ) : etaM57 τ=0 := by
  have hrows : ∀ i : Fin 7,
      HasSum (fun n : ℕ => ((row i).c : ℂ)*((rowPS ℂ i).coeff n*qnome τ^n))
        (((row i).c : ℂ)*etaMonomial i τ) := by
    intro i
    exact (realizes_row i τ).mul_left _
  have hsum : HasSum (fun n : ℕ =>
      ∑ i : Fin 7, ((row i).c : ℂ)*((rowPS ℂ i).coeff n*qnome τ^n))
      (etaM57 τ) := by
    unfold etaM57
    exact hasSum_sum (s := (Finset.univ : Finset (Fin 7))) (fun i _ => hrows i)
  have hz : (∑ i : Fin 7, PowerSeries.C ((row i).c : ℂ)*rowPS ℂ i)=0 := by
    rw [← parity_sum,parity_sum_zero]
  have hz' (n : ℕ) : ∑ i : Fin 7, ((row i).c : ℂ)*((rowPS ℂ i).coeff n*qnome τ^n)=0 := by
    have hh := congrArg (fun p : PowerSeries ℂ => p.coeff n) hz
    simp only [map_sum,PowerSeries.coeff_C_mul,map_zero] at hh
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,hh,zero_mul]
  simp only [hz'] at hsum
  have hzero : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
  exact hsum.unique hzero

end
end RNotes.PartI.Chapter17.M57Squared


