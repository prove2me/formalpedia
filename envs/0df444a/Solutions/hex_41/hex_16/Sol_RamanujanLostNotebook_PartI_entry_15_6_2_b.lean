-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_6_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:14:06.568777+00:00
-- url     : https://prove2.me/submissions/376d9397-337c-43c5-9ca6-2f423fe1304f

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_ea.hex_c5.Def_RamanujanLostNotebook_PartI_ch15_ch15G
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_f8.hex_fd.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EisensteinHasSum
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_6_2_b`

Title: Corrected evaluation of G b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.2, p. 344, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

namespace E1562B
open RNotes
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open UpperHalfPlane
open scoped BigOperators Topology MatrixGroups ModularForm Manifold

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

-- The coefficient and eta transports below specialize the proved
-- Chapter17/Entry_17_2_5 and Entry_17_2_12_Series machinery to level 5.
private lemma divisors5 : (5 : ℕ).divisors = {1,5} := by decide

private noncomputable def nomeC (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

private noncomputable def phaseC (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * z / 12)

private lemma nome_disk (τ : ℍ) : ‖nomeC (τ : ℂ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private lemma nome_scale (d : ℕ) (z : ℂ) :
    nomeC ((d : ℂ) * z) = nomeC z ^ d := by
  unfold nomeC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase_scale (d : ℕ) (z : ℂ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((d : ℂ) * z) / 12) =
      phaseC z ^ d := by
  unfold phaseC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase_power (s : ℕ) (z : ℂ) :
    phaseC z ^ (24*s) = nomeC z ^ s := by
  unfold phaseC nomeC
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d : ℂ) * z) = phaseC z ^ d * eulerDisk643 (nomeC z ^ d) := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct]
  unfold RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct
  change Complex.exp ((Real.pi : ℂ) * Complex.I * ((d : ℂ)*z) / 12) *
    eulerDisk643 (nomeC ((d : ℂ)*z)) = _
  rw [phase_scale, nome_scale]

private noncomputable def basePS : PowerSeries ℂ :=
  RNotesQseries.PartIV.Ch19.qPochInfPS ℂ

private noncomputable def lanePS (d : ℕ) (hd : d ≠ 0) (e : ℕ) : PowerSeries ℂ :=
  PowerSeries.expand d hd (basePS ^ e)

private lemma monomialHasSum (q : ℂ) (s : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℂ)^s) * q^n)
      (q^s) := by
  refine (hasSum_ite_eq s (q^s)).congr_fun ?_
  intro n
  by_cases hn : n=s <;> simp [PowerSeries.coeff_X_pow, hn]

private lemma mulHasSum {p r : PowerSeries ℂ} {q A B : ℂ}
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q^n) A)
    (hr : HasSum (fun n : ℕ => PowerSeries.coeff n r * q^n) B) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p*r) * q^n) (A*B) :=
  hasSum_coeff_mul643 p r q A B hp hr

private lemma powHasSum {p : PowerSeries ℂ} {q A : ℂ}
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q^n) A) (e : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p^e) * q^n) (A^e) := by
  induction e with
  | zero => simpa only [pow_zero] using monomialHasSum q 0
  | succ e ih =>
    simp only [pow_succ]
    exact mulHasSum ih hp

private lemma baseHasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => PowerSeries.coeff n basePS * q^n) (eulerDisk643 q) :=
  hasSum_qPochInfPS_complex643 q hq

private lemma laneHasSum (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : d ≠ 0) (e : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (lanePS d hd e) * q^n)
      (eulerDisk643 (q^d)^e) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  have h := powHasSum (baseHasSum (q^d) hqd) e
  let g : ℕ → ℂ := fun n => PowerSeries.coeff n (lanePS d hd e) * q^n
  have hinj : Function.Injective (fun n : ℕ => d*n) := by
    intro i j hij
    exact mul_left_cancel₀ hd hij
  have hz : ∀ n, n ∉ Set.range (fun m : ℕ => d*m) → g n = 0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
    change PowerSeries.coeff n (PowerSeries.expand d hd (basePS ^ e)) * q^n = 0
    have hcoeff : PowerSeries.coeff n (PowerSeries.expand d hd (basePS ^ e)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd d hd (basePS ^ e) hnd
    simp only [hcoeff, zero_mul]
  have hc : HasSum (g ∘ fun m : ℕ => d*m) (eulerDisk643 (q^d)^e) := by
    refine h.congr_fun ?_
    intro n
    change PowerSeries.coeff (d*n) (lanePS d hd e) * q^(d*n) = _
    unfold lanePS
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  exact (hinj.hasSum_iff hz).mp hc

private lemma qParam_one (τ : ℍ) :
    Function.Periodic.qParam (1:ℝ) (τ:ℂ) = nomeC (τ:ℂ) := by
  simp [Function.Periodic.qParam, nomeC, mul_comm, mul_left_comm, mul_assoc]


-- Inclusive Sturm bound for weight 20 at level 5.
def cutoff : ℕ := 10
def count (d : ℕ) : ℕ := cutoff/d+1

def ep (R : Type*) [CommRing R] : PowerSeries R :=
  RNotesQseries.PartIV.Ch19.qPochInfPS R

def epD (R : Type*) [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    PowerSeries R := PowerSeries.expand d hd (ep R)

def epN (R : Type*) [CommRing R] (d N : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.range N, (1-PowerSeries.X^(d*(k+1)))

private def rowPS (R : Type*) [CommRing R] (a b s : ℕ) : PowerSeries R :=
  PowerSeries.X^s * (epD R 1 (by decide))^a * (epD R 5 (by decide))^b

private def rowFinitePS (a b s : ℕ) : PowerSeries ℤ :=
  PowerSeries.X^s * (epN ℤ 1 (count 1))^a * (epN ℤ 5 (count 5))^b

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

private theorem row_agrees (a b s : ℕ) : Agrees (rowPS ℤ a b s) (rowFinitePS a b s) := by
  unfold rowPS rowFinitePS
  exact agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _))
    (agrees_pow (epD_agrees 5 (by decide)) _)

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

private def rowVec (a b s : ℕ) : List ℤ :=
  block48 5 b (count 5) (block48 1 a (count 1) (seed48 s))

private theorem rowVec_rep (a b s : ℕ) : Rep (rowVec a b s) (rowFinitePS a b s) := by
  unfold rowVec rowFinitePS
  exact block48_rep _ _ _ _ _ (block48_rep _ _ _ _ _ (seed48_rep _))

private theorem rowPS_coeff_int (a b s n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℤ a b s).coeff n = ((rowVec a b s)[n]?).getD 0 := by
  have h := rowVec_rep a b s n hn
  rw [row_agrees a b s n hn]
  exact (congrArg (fun x : Option ℤ => x.getD 0) h).symm

private theorem rowPS_map (a b s : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ a b s) = rowPS ℂ a b s := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private theorem rowPS_coeff_complex (a b s n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ a b s).coeff n = (((rowVec a b s)[n]?).getD 0 : ℂ) := by
  rw [← rowPS_map,PowerSeries.coeff_map,rowPS_coeff_int a b s n hn] <;> rfl

private def tab (l : List ℤ) (n : ℕ) : ℤ := (l[n]?).getD 0

private def table0 : List ℤ := [0,0,1,-38,665,-7030,49210,-231954,684095,-757720,-3205680]

private theorem vec0 : rowVec 38 2 2 = table0 := by decide +kernel

private theorem coeff0 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 38 2 2).coeff n = (tab table0 n : ℂ) := by
  rw [rowPS_coeff_complex 38 2 2 n hn,vec0]
  rfl

private def table1 : List ℤ := [0,0,0,1,-32,464,-3968,21576,-72392,109376,211584]

private theorem vec1 : rowVec 32 8 3 = table1 := by decide +kernel

private theorem coeff1 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 32 8 3).coeff n = (tab table1 n : ℂ) := by
  rw [rowPS_coeff_complex 32 8 3 n hn,vec1]
  rfl

private def table2 : List ℤ := [0,0,0,0,1,-26,299,-1950,7475,-13768,-11856]

private theorem vec2 : rowVec 26 14 4 = table2 := by decide +kernel

private theorem coeff2 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 26 14 4).coeff n = (tab table2 n : ℂ) := by
  rw [rowPS_coeff_complex 26 14 4 n hn,vec2]
  rfl

private def table3 : List ℤ := [0,0,0,0,0,1,-20,170,-760,1615,456]

private theorem vec3 : rowVec 20 20 5 = table3 := by decide +kernel

private theorem coeff3 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 20 20 5).coeff n = (tab table3 n : ℂ) := by
  rw [rowPS_coeff_complex 20 20 5 n hn,vec3]
  rfl

private def table4 : List ℤ := [0,0,0,0,0,0,1,-14,77,-182,0]

private theorem vec4 : rowVec 14 26 6 = table4 := by decide +kernel

private theorem coeff4 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 14 26 6).coeff n = (tab table4 n : ℂ) := by
  rw [rowPS_coeff_complex 14 26 6 n hn,vec4]
  rfl

private def table5 : List ℤ := [0,0,0,0,0,0,0,1,-8,20,0]

private theorem vec5 : rowVec 8 32 7 = table5 := by decide +kernel

private theorem coeff5 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 8 32 7).coeff n = (tab table5 n : ℂ) := by
  rw [rowPS_coeff_complex 8 32 7 n hn,vec5]
  rfl

private def table6 : List ℤ := [0,0,0,0,0,0,0,0,1,-2,-1]

private theorem vec6 : rowVec 2 38 8 = table6 := by decide +kernel

private theorem coeff6 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 2 38 8).coeff n = (tab table6 n : ℂ) := by
  rw [rowPS_coeff_complex 2 38 8 n hn,vec6]
  rfl

private def table7 : List ℤ := [0,0,1,-8,20,0,-70,56,120,-160,-125]

private theorem vec7 : rowVec 8 8 2 = table7 := by decide +kernel

private theorem coeff7 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 8 8 2).coeff n = (tab table7 n : ℂ) := by
  rw [rowPS_coeff_complex 8 8 2 n hn,vec7]
  rfl

private lemma rowHasSum (q : ℂ) (hq : ‖q‖ < 1) (a b s : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (rowPS ℂ a b s) * q^n)
      (q^s * eulerDisk643 q^a * eulerDisk643 (q^5)^b) := by
  have h1 : HasSum (fun n : ℕ => PowerSeries.coeff n (epD ℂ 1 (by decide)) * q^n)
      (eulerDisk643 q) := by
    simpa only [epD,ep,lanePS,basePS,pow_one] using laneHasSum q hq 1 (by decide) 1
  have h5 : HasSum (fun n : ℕ => PowerSeries.coeff n (epD ℂ 5 (by decide)) * q^n)
      (eulerDisk643 (q^5)) := by
    simpa only [epD,ep,lanePS,basePS,pow_one] using laneHasSum q hq 5 (by decide) 1
  unfold rowPS
  exact mulHasSum (mulHasSum (monomialHasSum q s) (powHasSum h1 a)) (powHasSum h5 b)

private def etaRow (a b : ℕ) (d : ℕ) : ℤ :=
  if d=1 then (a:ℤ) else if d=5 then (b:ℤ) else 0

private lemma etaMon (a b : ℕ) (z : ℂ) :
    etaQuotient 5 (etaRow a b) z =
      ModularForm.eta z^a * ModularForm.eta (5*z)^b := by
  norm_num [etaQuotient,divisors5,etaRow,Finset.prod_insert,zpow_natCast] <;> ring

private lemma etaValue (a b s : ℕ) (h : a+5*b=24*s) (τ : ℍ) :
    etaQuotient 5 (etaRow a b) (τ:ℂ) =
      nomeC (τ:ℂ)^s * eulerDisk643 (nomeC (τ:ℂ))^a *
        eulerDisk643 (nomeC (τ:ℂ)^5)^b := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa only [Nat.cast_one,one_mul,pow_one] using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := by
    simpa only [Nat.cast_ofNat] using eta_scale 5 z
  change etaQuotient 5 (etaRow a b) z = _
  rw [etaMon,h1,h5]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = (phaseC z^a * phaseC z^(5*b)) *
        (eulerDisk643 (nomeC z)^a * eulerDisk643 (nomeC z^5)^b) := by ring
    _ = _ := by rw [← pow_add,h,phase_power]; ring

private lemma rowExpansion {k : ℕ} (a b s : ℕ) (F : ModularForm (Gamma0Real 5) (k:ℤ))
    (hF : ∀ τ : ℍ, F τ = etaQuotient 5 (etaRow a b) (τ:ℂ))
    (h : a+5*b=24*s) : gamma0QExpansion F = rowPS ℂ a b s := by
  ext n
  symm
  unfold gamma0QExpansion
  refine ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun m : ℕ => PowerSeries.coeff m (rowPS ℂ a b s))
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 5) ?_ n
  intro τ
  rw [hF τ,etaValue a b s h τ]
  simpa only [qParam_one,smul_eq_mul] using rowHasSum (nomeC (τ:ℂ)) (nome_disk τ) a b s

private lemma criterion0 : EtaQuotientCriterion 5 (etaRow 38 2) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(1:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion1 : EtaQuotientCriterion 5 (etaRow 32 8) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(4:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion2 : EtaQuotientCriterion 5 (etaRow 26 14) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(7:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion3 : EtaQuotientCriterion 5 (etaRow 20 20) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(10:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion4 : EtaQuotientCriterion 5 (etaRow 14 26) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(13:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion5 : EtaQuotientCriterion 5 (etaRow 8 32) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(16:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion6 : EtaQuotientCriterion 5 (etaRow 2 38) 20 := by
  refine ⟨by decide, by decide, ?_, ⟨10, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(19:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion7 : EtaQuotientCriterion 5 (etaRow 8 8) 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide,
    ⟨(5:ℚ)^(4:ℕ), ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight,divisors5,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors5,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold etaRow
    split_ifs <;> norm_num

private noncomputable def restrictMF {Γ Δ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} (h : Γ ≤ Δ) (F : ModularForm Δ k) : ModularForm Γ k where
  toSlashInvariantForm :=
    { toFun := F
      slash_action_eq' := fun g hg => F.slash_action_eq' g (h hg) }
  holo' := F.holo'
  bdd_at_cusps' := fun hc => F.bdd_at_cusps' (hc.mono h)

private lemma gamma5_le_SL : Gamma0Real 5 ≤ 𝒮ℒ := by
  intro g hg
  rcases hg with ⟨γ,hγ,rfl⟩
  exact ⟨γ,rfl⟩


private def E6low : ModularForm (Gamma0Real 5) 6 :=
  restrictMF gamma5_le_SL ModularForm.E₆

private theorem B6 : bernoulli 6 = 1/42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli,bernoulli'_def]
  norm_num [Finset.sum_range_succ,h5]
  <;> norm_num [show Nat.choose 6 2 = 15 by decide,
    show Nat.choose 6 4 = 15 by decide]

private theorem E6_I_zero :
    ModularForm.E (k := 6) (by decide) UpperHalfPlane.I = 0 := by
  let g := ModularForm.E (k := 6) (by decide)
  have hfix : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    change (-Complex.I)⁻¹ = Complex.I
    field_simp [Complex.I_ne_zero]
    exact Complex.I_sq.symm
  have htrans : g (ModularGroup.S • UpperHalfPlane.I) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S))
          (UpperHalfPlane.I : ℂ) ^ ((6 : ℕ) : ℤ) * g UpperHalfPlane.I :=
    SlashInvariantForm.slash_action_eqn'' g
      (MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩) UpperHalfPlane.I
  rw [hfix,ModularGroup.denom_S,UpperHalfPlane.coe_I] at htrans
  have hI6 : Complex.I^(6:ℤ) = -1 := by
    rw [show (6:ℤ)=((6:ℕ):ℤ) by norm_num,zpow_natCast,
      show (6:ℕ)=2*3 by decide,pow_mul,Complex.I_sq]
    norm_num
  change g UpperHalfPlane.I = Complex.I^(6:ℤ)*g UpperHalfPlane.I at htrans
  rw [hI6] at htrans
  change g UpperHalfPlane.I = 0
  linear_combination htrans/2


private def ec (n : ℕ) : ℤ :=
  (if n=0 then 1 else 0) - 504*(ArithmeticFunction.sigma 5 n : ℤ)

private def ePS : PowerSeries ℂ := PowerSeries.mk (fun n => (ec n : ℂ))

private lemma ec_coeff (n : ℕ) : ePS.coeff n = (ec n : ℂ) := by
  simp [ePS]

private def sigmaSum (k : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, (ArithmeticFunction.sigma k (n:ℕ) : ℂ) * q^(n:ℕ)

private lemma e6Value (τ : ℍ) :
    ModularForm.E₆ τ = 1 - 504*sigmaSum 5 (nomeC (τ:ℂ)) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by decide) (by decide) τ
  rw [B6] at h
  norm_num [sigmaSum,nomeC,zpow_natCast] at h ⊢ <;> linear_combination h

private lemma e6HasSum (τ : ℍ) :
    HasSum (fun n : ℕ => ePS.coeff n * nomeC (τ:ℂ)^n) (E6low τ) := by
  let q := nomeC (τ:ℂ)
  have hc : HasSum (fun n : ℕ => (if n=0 then (1:ℂ) else 0)*q^n) 1 := by
    convert (hasSum_ite_eq (0:ℕ) (1:ℂ)) using 1
    funext n
    by_cases hn : n=0 <;> simp [hn]
  have hs := (hasSum_sigma_nat643 5 (nome_disk τ)).mul_left (504:ℂ)
  have hh := hc.sub hs
  change HasSum (fun n : ℕ => ePS.coeff n*q^n) (ModularForm.E₆ τ)
  rw [e6Value]
  have hf : (fun n : ℕ => ePS.coeff n*q^n) =
      fun n : ℕ => (if n=0 then (1:ℂ) else 0)*q^n -
        504*((ArithmeticFunction.sigma 5 n:ℂ)*q^n) := by
    funext n
    rw [ec_coeff]
    unfold ec
    by_cases hn : n=0 <;> simp only [hn,if_pos,if_neg] <;> push_cast <;> ring
  rw [hf]
  exact hh

private lemma e6Expansion : gamma0QExpansion E6low = ePS := by
  ext n
  symm
  unfold gamma0QExpansion
  refine ModularFormClass.qExpansion_coeff_unique (f := E6low)
    (c := fun m : ℕ => ePS.coeff m)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 5) ?_ n
  intro τ
  simpa only [qParam_one,smul_eq_mul] using e6HasSum τ

private def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), a i*b (n-i)

private lemma coeffMulJet (p r : PowerSeries ℂ) (a b : ℕ → ℤ)
    (hp : ∀ n ≤ cutoff, p.coeff n = (a n:ℂ))
    (hr : ∀ n ≤ cutoff, r.coeff n = (b n:ℂ))
    (n : ℕ) (hn : n ≤ cutoff) :
    (p*r).coeff n = (conv a b n : ℂ) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold conv
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  rw [hp i (hi'.trans hn),hr (n-i) ((Nat.sub_le n i).trans hn)]

-- Both sides are concrete integer convolutions, not approximate values.
private lemma finiteIdentity (n : ℕ) (hn : n ≤ cutoff) :
    conv (conv ec ec) (tab table7) n =
      tab table0 n - 978*tab table1 n + 196875*tab table2 n +
      20312500*tab table3 n + 615234375*tab table4 n +
      7324218750*tab table5 n + 30517578125*tab table6 n := by
  unfold cutoff at hn
  interval_cases n <;> decide +kernel

private lemma qexp_add (F G : ModularForm (Gamma0Real 5) 20) :
    gamma0QExpansion (F+G) = gamma0QExpansion F + gamma0QExpansion G := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_add] using ModularForm.qExpansion_add
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 5) F G

private lemma qexp_smul (c : ℂ) (F : ModularForm (Gamma0Real 5) 20) :
    gamma0QExpansion (c • F) = c • gamma0QExpansion F := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_smul] using ModularForm.qExpansion_smul
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 5) c F

private lemma bound5 : SturmBound 5 20 = cutoff := by
  have hp : Nat.primeFactors 5 = {5} :=
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)
  norm_num [SturmBound, Gamma0_index, gamma0Rad, hp, cutoff]

-- All eight eta-products have nonnegative exponents and genuine
-- modular-form witnesses. The common multiplier is eta(z)^8 eta(5z)^8.
private theorem etaIdentity (τ : ℍ) :
    ModularForm.E₆ τ^2 * (ModularForm.eta (τ:ℂ)^8 *
      ModularForm.eta (5*(τ:ℂ))^8) =
    ModularForm.eta (τ:ℂ)^2 * ModularForm.eta (5*(τ:ℂ))^2 *
      (ModularForm.eta (τ:ℂ)^12 - 500*ModularForm.eta (τ:ℂ)^6*
        ModularForm.eta (5*(τ:ℂ))^6 - 15625*ModularForm.eta (5*(τ:ℂ))^12)^2 *
      (ModularForm.eta (τ:ℂ)^12 + 22*ModularForm.eta (τ:ℂ)^6*
        ModularForm.eta (5*(τ:ℂ))^6 + 125*ModularForm.eta (5*(τ:ℂ))^12) := by
  obtain ⟨F0,h0⟩ := etaQuotientModularCriterion 5 (etaRow 38 2) 20 criterion0
  have he0 := rowExpansion 38 2 2 F0 h0 (by decide)
  obtain ⟨F1,h1⟩ := etaQuotientModularCriterion 5 (etaRow 32 8) 20 criterion1
  have he1 := rowExpansion 32 8 3 F1 h1 (by decide)
  obtain ⟨F2,h2⟩ := etaQuotientModularCriterion 5 (etaRow 26 14) 20 criterion2
  have he2 := rowExpansion 26 14 4 F2 h2 (by decide)
  obtain ⟨F3,h3⟩ := etaQuotientModularCriterion 5 (etaRow 20 20) 20 criterion3
  have he3 := rowExpansion 20 20 5 F3 h3 (by decide)
  obtain ⟨F4,h4⟩ := etaQuotientModularCriterion 5 (etaRow 14 26) 20 criterion4
  have he4 := rowExpansion 14 26 6 F4 h4 (by decide)
  obtain ⟨F5,h5⟩ := etaQuotientModularCriterion 5 (etaRow 8 32) 20 criterion5
  have he5 := rowExpansion 8 32 7 F5 h5 (by decide)
  obtain ⟨F6,h6⟩ := etaQuotientModularCriterion 5 (etaRow 2 38) 20 criterion6
  have he6 := rowExpansion 2 38 8 F6 h6 (by decide)
  obtain ⟨F7,h7⟩ := etaQuotientModularCriterion 5 (etaRow 8 8) 8 criterion7
  have he7 := rowExpansion 8 8 2 F7 h7 (by decide)
  let L : ModularForm (Gamma0Real 5) 20 := (E6low.mul E6low).mul F7
  let R : ModularForm (Gamma0Real 5) 20 :=
    F0 + (-978:ℂ) • F1 + (196875:ℂ) • F2 +
      (20312500:ℂ) • F3 + (615234375:ℂ) • F4 +
      (7324218750:ℂ) • F5 + (30517578125:ℂ) • F6
  have hL : gamma0QExpansion L = (ePS*ePS)*rowPS ℂ 8 8 2 := by
    change UpperHalfPlane.qExpansion 1
      (((E6low.mul E6low).mul F7 : ModularForm (Gamma0Real 5) 20) : ℍ → ℂ) = _
    rw [ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1)
      (gamma0_one_mem_strictPeriods 5) (E6low.mul E6low) F7,
      ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1)
      (gamma0_one_mem_strictPeriods 5) E6low E6low]
    change gamma0QExpansion E6low * gamma0QExpansion E6low * gamma0QExpansion F7 = _
    rw [e6Expansion,he7]
  have hLR : L = R := by
    apply sturm_eq_of_coeff_eq 5 20 (by decide)
    intro n hn
    rw [bound5] at hn
    rw [hL,coeffMulJet _ _ _ _
      (coeffMulJet ePS ePS ec ec (fun n _ => ec_coeff n) (fun n _ => ec_coeff n))
      coeff7 n hn]
    have hc := finiteIdentity n hn
    simp only [R,qexp_add,qexp_smul,he0,he1,he2,he3,he4,he5,he6,
      map_add,PowerSeries.coeff_smul,smul_eq_mul,
      coeff0 n hn,coeff1 n hn,coeff2 n hn,coeff3 n hn,coeff4 n hn,
      coeff5 n hn,coeff6 n hn]
    push_cast at hc
    have hc' : (↑(conv (conv ec ec) (tab table7) n):ℂ) =
        (tab table0 n:ℂ) - 978*(tab table1 n:ℂ) + 196875*(tab table2 n:ℂ) +
        20312500*(tab table3 n:ℂ) + 615234375*(tab table4 n:ℂ) +
        7324218750*(tab table5 n:ℂ) + 30517578125*(tab table6 n:ℂ) := by
      exact_mod_cast hc
    linear_combination hc'
  have hh := congrArg (fun F : ModularForm (Gamma0Real 5) 20 => F τ) hLR
  change ModularForm.E₆ τ * ModularForm.E₆ τ * F7 τ =
    F0 τ + (-978:ℂ)*F1 τ + 196875*F2 τ + 20312500*F3 τ +
      615234375*F4 τ + 7324218750*F5 τ + 30517578125*F6 τ at hh
  rw [h0 τ,h1 τ,h2 τ,h3 τ,h4 τ,h5 τ,h6 τ,h7 τ] at hh
  simp only [etaMon] at hh
  linear_combination hh

open RNotes.PartI.Chapter02.Entry_2_5_1
open RNotes.PartI.Chapter02.T1RRAnalytic
open RNotes.PartI.Chapter03.RRRealQuinticConsequences

private def q0 : ℝ := nome251 1

private lemma q0_pos : 0 < q0 := nome251_pos _
private lemma q0_lt : q0 < 1 := nome251_lt_one _ (by norm_num)

private lemma d_exact : defect q0 = 250+125*Real.sqrt 5 := by
  let a := etaR251 1
  let b := etaR251 5
  let D := defect q0
  let s := Real.sqrt (5:ℝ)
  have ha : 0 < a := etaR251_pos 1 (by norm_num)
  have hb : 0 < b := etaR251_pos 5 (by norm_num)
  have h1 := etaR251_cast 1 (by norm_num)
  change (a:ℂ) = ModularForm.eta ((1:ℂ)*Complex.I) at h1
  rw [one_mul] at h1
  have h5 := etaR251_cast 5 (by norm_num)
  change (b:ℂ) = ModularForm.eta ((5:ℂ)*Complex.I) at h5
  have hz := etaIdentity UpperHalfPlane.I
  rw [show ModularForm.E₆ UpperHalfPlane.I=0 from E6_I_zero,
    UpperHalfPlane.coe_I, ← h1, ← h5,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hz
  have hr : a^2*b^2*(a^12-500*a^6*b^6-15625*b^12)^2 *
      (a^12+22*a^6*b^6+125*b^12) = 0 := by
    exact_mod_cast hz.symm
  have hp : a^12-500*a^6*b^6-15625*b^12 = 0 := by
    by_contra hn
    have hq : 0 < a^12+22*a^6*b^6+125*b^12 := by positivity
    exact (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hb.ne'))
      (pow_ne_zero 2 hn)) hq.ne') hr
  have hD : D=a^6/b^6 := by
    have h := defect_eta 1 (by norm_num)
    change defect (nome251 1) = a^6/b^6
    rw [h,mul_one]
    change (a^2/b^2)^3 = a^6/b^6
    rw [div_pow,← pow_mul,← pow_mul]
  have hpoly : D^2-500*D-15625=0 := by
    rw [hD]
    field_simp [hb.ne'] <;> linear_combination hp
  have hDp : 0 < D := defect_pos q0 q0_pos q0_lt
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have hs_gt : 2 < s := by
    by_contra! h
    have hh := mul_le_mul h h hs (by norm_num : (0:ℝ)≤2)
    nlinarith only [hh,hs2]
  have hf : (D-(250+125*s))*(D-(250-125*s))=0 := by
    linear_combination hpoly-15625*hs2
  have hne : D-(250-125*s) ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hne)

private lemma f_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch15F q = RNotes.PartI.Chapter02.T1RRAnalytic.E q := by
  have h := poch_cast q q (by simpa only [abs_of_pos h0] using h1)
  change (RNotes.PartI.Chapter02.T1RRAnalytic.E q : ℂ) = eulerF (q:ℂ) at h
  unfold ch15F
  rw [← h,Complex.ofReal_re]

private lemma u_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch15U q = RNotes.PartI.Chapter02.R q := by
  have h := unit_cast q h0 h1
  simp only [RNotes.PartI.Chapter01.Entry_1_3_1_Products.U,
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct,pow_one] at h
  change (unit q:ℂ) =
    (qPochInf (q:ℂ) ((q:ℂ)^5)*qPochInf ((q:ℂ)^4) ((q:ℂ)^5)) /
      (qPochInf ((q:ℂ)^2) ((q:ℂ)^5)*qPochInf ((q:ℂ)^3) ((q:ℂ)^5)) at h
  unfold ch15U
  rw [← h,Complex.ofReal_re]
  exact (R_product q h0 h1).symm

private theorem special_value :
    ch15G q0 = 6*Real.rpow 5 (1/4:ℝ)*(3+Real.sqrt 5) := by
  let q := q0
  let D := defect q
  let x := (RNotes.PartI.Chapter02.R q)^5
  let s := Real.sqrt (5:ℝ)
  let c : ℝ := (5:ℝ)^(1/4:ℝ)
  have hq0 : 0<q := q0_pos
  have hq1 : q<1 := q0_lt
  have h50 : 0<q^5 := pow_pos hq0 5
  have h51 : q^5<1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hE := E_pos q hq0 hq1
  have hE5 := E_pos (q^5) h50 h51
  have hD : D=250+125*s := d_exact
  have hDp : 0<D := defect_pos q hq0 hq1
  have hx : 0<x := pow_pos (R_pos q hq0 hq1) 5
  have hs2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have hs : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hc : 0<c := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 : c^2=s := by
    change ((5:ℝ)^(1/4:ℝ))^(2:ℕ) = Real.sqrt 5
    calc
      _ = (5:ℝ)^((1/4:ℝ)*(2:ℝ)) :=
        (Real.rpow_mul_natCast (x := (5:ℝ)) (by norm_num) (1/4:ℝ) 2).symm
      _ = _ := by rw [Real.sqrt_eq_rpow]; norm_num
  have hL : ch15Lambda q = 1/D := by
    unfold ch15Lambda
    rw [f_bridge q hq0 hq1,f_bridge (q^5) h50 h51]
    change _ = 1/(RNotes.PartI.Chapter02.T1RRAnalytic.E q^6 /
      (q*RNotes.PartI.Chapter02.T1RRAnalytic.E (q^5)^6))
    field_simp [hE.ne',hE5.ne',hq0.ne'] <;> ring
  have hLp : 0 < ch15Lambda q := by rw [hL]; exact one_div_pos.mpr hDp
  have hdiff : 1/x-x = D+11 := by
    have hh := defect_eq q hq0 hq1
    change 1/x-x-11=D at hh
    linarith only [hh]
  have hmul : x*(1/x)=1 := by field_simp [hx.ne']
  have hsum : (x+1/x)^2 = (D+11)^2+4 := by
    rw [← hdiff]
    linear_combination 4*hmul
  have hG : ch15G q = 2*Real.sqrt (ch15Lambda q)*(x+1/x) := by
    unfold ch15G
    rw [u_bridge q hq0 hq1]
  have hGp : 0<ch15G q := by
    rw [hG]
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hLp))
      (add_pos hx (one_div_pos.mpr hx))
  have hinv : 125/D=s-2 := by
    apply (div_eq_iff hDp.ne').2
    rw [hD]
    linear_combination -125*hs2
  have hsq : (ch15G q)^2=(6*c*(3+s))^2 := by
    calc
      _ = 4*(D+22+125/D) := by
        rw [hG,mul_pow,mul_pow,Real.sq_sqrt hLp.le,hL,hsum]
        field_simp [hDp.ne'] <;> ring
      _ = 4*(270+126*s) := by rw [hinv,hD]; ring
      _ = _ := by
        rw [mul_pow,mul_pow,hc2]
        linear_combination -(216+36*s)*hs2
  have hr : 0≤6*c*(3+s) :=
    mul_nonneg (mul_nonneg (by norm_num) hc.le) (by linarith)
  apply (mul_self_inj_of_nonneg hGp.le hr).mp
  simpa only [pow_two] using hsq

end
end E1562B

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch15G (Real.exp (-2 * Real.pi)) =
      6 * Real.rpow 5 (1 / 4 : ℝ) * (3 + Real.sqrt 5) := by
  simpa only [E1562B.q0, RNotes.PartI.Chapter02.Entry_2_5_1.nome251, mul_one] using
    E1562B.special_value