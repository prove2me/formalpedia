-- Prove2me | solution 1 for Gaps246.retained_kernel_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:48:00.951774+00:00
-- url     : https://prove2.me/submissions/c47114b4-3c7d-46e1-b70b-78bb42e30d32

import Theorems.hex_30.hex_a8.Thm_Gaps246_prime_kernel_error
import Theorems.hex_3e.hex_15.Thm_Gaps246_prime_kernel_expansion
import Mathlib
import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps
noncomputable section
/- Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
   Adapted sieve setup from PrimeGapsLib with a direct finite kernel expansion. -/
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
open Finset
open scoped ArithmeticFunction.Moebius

namespace XC
open Finset
variable {k : ℕ}
abbrev Col (k : ℕ) := Option (Fin k)
def choices (i : Col k) : Finset (Col k) := {none, i}
lemma rep (d : Fin k → ℕ) (hd : Squarefree (∏ i, d i)) (p : ℕ) (hp : p.Prime) (i : Fin k) :
    shade d p = some i ↔ p ∣ d i := by
  classical
  unfold shade
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro he; rw [← he]; exact h.choose_spec
    · intro hi
      by_contra he
      have hcop := Nat.coprime_of_squarefree_mul (hd.squarefree_of_dvd
        (show d h.choose * d i ∣ ∏ j, d j from by
          rw [← mul_prod_erase _ d (mem_univ h.choose)]
          exact mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩))))
      exact hp.one_lt.ne' ((hcop.coprime_dvd_left h.choose_spec).eq_one_of_dvd hi)
  · rename_i h
    exact iff_of_false (by simp) (fun hh => h ⟨i,hh⟩)

variable {P : Finset ℕ}
def make (a : P → Col k) (i : Fin k) : ℕ :=
  ∏ p : P, if a p = some i then p.val else 1

lemma make_dvd (pr : ∀ p : P, p.val.Prime) (a : P → Col k) (i) (p : P) :
    p.val ∣ make a i ↔ a p = some i := by
  unfold make
  rw [← prod_filter]
  constructor
  · intro ht
    obtain ⟨j,hj,hpj⟩ := (pr p).prime.exists_mem_finset_dvd ht
    have eq : p = j := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (pr p) (pr j)).mp hpj)
    rw [eq]; exact (mem_filter.mp hj).2
  · exact fun h => dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma factor (P : Finset ℕ) (pr : ∀ p : P, p.val.Prime)
    (n : ℕ) (hn : 0 < n) (hs : n.primeFactors ⊆ P) (f : ℕ → ℝ) :
    (∏ p ∈ n.primeFactors, f p) = ∏ p : P, if p.val ∣ n then f p.val else 1 := by
  rw [← prod_filter]
  symm
  refine prod_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (by intros; rfl)
  · exact fun p h => Nat.mem_primeFactors.mpr ⟨pr p,(mem_filter.mp h).2,hn.ne'⟩
  · exact fun p h => ⟨⟨p,hs h⟩,mem_filter.mpr ⟨mem_univ _,Nat.dvd_of_mem_primeFactors h⟩,rfl⟩

lemma make_eq (pr : ∀ p : P, p.val.Prime)
    (d : Fin k → ℕ) (hd : Squarefree (∏ i, d i))
    (hs : ∀ i, (d i).primeFactors ⊆ P) :
    make (fun p : P => shade d p.val) = d := by
  funext i
  have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
  have h := factor P pr (d i) (Nat.pos_of_ne_zero sq.ne_zero) (hs i) (fun p => (p:ℝ))
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h]
  unfold make
  rw [Nat.cast_prod]
  exact prod_congr rfl fun p _ => by simp [rep d hd _ (pr p)]

lemma submake (pr : ∀ p : P, p.val.Prime) (a b : P → Col k)
    (h : ∀ p, a p ∈ choices (b p)) : ∀ i, make a i ∣ make b i := by
  intro i
  unfold make
  refine prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  have hh : a p = none ∨ a p = b p := by simpa [choices] using h p
  rcases hh with hh | hh <;> simp [hh]

lemma heq (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P) :
    (∏ i, ((d i).totient:ℝ)) =
    ∏ p : P, if shade d p.val = none then (1:ℝ) else (p.val:ℝ)-1 := by
  have h (i) : ((d i).totient:ℝ) =
      ∏ p : P, if shade d p.val = some i then (p.val:ℝ)-1 else 1 := by
    have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
    have hn := Nat.pos_of_ne_zero sq.ne_zero
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,Nat.div_self hn,one_mul,Nat.cast_prod]
    refine Eq.trans ?_ ((factor P pr (d i) hn (hs i) (fun p => (p:ℝ)-1)).trans ?_)
    · exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    · exact prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p)]
  simp_rw [h]
  rw [Finset.prod_comm (s := (univ : Finset (Fin k)))]
  refine prod_congr rfl fun p _ => ?_
  cases shade d p.val <;> simp

lemma phiEntry (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P) (m : Fin k) :
    ((d m).totient:ℝ) = ∏ p : P, if shade d p.val = some m then (p.val:ℝ)-1 else 1 := by
  have h (i) : ((d i).totient:ℝ) =
      ∏ p : P, if shade d p.val = some i then (p.val:ℝ)-1 else 1 := by
    have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
    have hn := Nat.pos_of_ne_zero sq.ne_zero
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,Nat.div_self hn,one_mul,Nat.cast_prod]
    refine Eq.trans ?_ ((factor P pr (d i) hn (hs i) (fun p => (p:ℝ)-1)).trans ?_)
    · exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    · exact prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p)]
  exact h m
abbrev Tag (k : ℕ) := Option (Col k × Col k)
def ideal (m : Fin k) (p : ℝ) (x y : Col k) :=
  if stripM m x = stripM m y then
    if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
  else 0
def term (m : Fin k) (p : ℝ) (x y : Col k) : Tag k → ℝ
  | none => ideal m p x y
  | some z => if (x,y) = z then primeKernel m p x y - ideal m p x y else 0
def cost (p : ℝ) : Tag k → ℝ
  | none => 1
  | some _ => 3/(p-1)^2
def keep (t : Tag k) (x : Col k) := if t = none then x else none
lemma bound (m : Fin k) (p : ℝ) (hp : 2 ≤ p) (x y : Col k) (t : Tag k) :
    |term m p x y t| ≤ (1/localPhi p (keep t x)) *
      (1 / (if keep t y = some m then p-1 else 1)) * cost p t := by
  have h : 0 < p-1 := by linarith
  cases t with
  | some z =>
    simp only [term,keep,cost,localPhi,reduceCtorEq,if_false,if_true,div_one,mul_one,one_mul]
    split
    · exact Gaps246.prime_kernel_error m p hp x y
    · rw [abs_zero]; positivity
  | none =>
    simp only [term,keep,cost,if_true,mul_one,ideal]
    by_cases hxy : stripM m x = stripM m y
    · rw [if_pos hxy]
      by_cases hy : y = some m
      · subst y
        rw [hxy]
        simp [stripM,localPhi,abs_of_pos h]
        <;> split_ifs <;> simp [abs_of_pos h] <;> field_simp
      · have he : stripM m x = y := by simpa [stripM,hy] using hxy
        rw [he,if_neg hy]
        by_cases hx : x = some m
        · subst x
          have : y = none := by rw [← he]; simp [stripM]
          rw [this]
          simp [localPhi,abs_of_pos h]
        · have : x = y := by simpa [stripM,hx] using he
          rw [← this]
          by_cases h0 : x = none <;> simp [h0,localPhi,abs_of_pos h]
    · rw [if_neg hxy,abs_zero]
      unfold localPhi
      split_ifs <;> positivity
lemma recover (m : Fin k) (p : ℝ) (x y : Col k) (t : Tag k) (hn : term m p x y t ≠ 0) :
    (x,y) = t.getD (keep t x, if keep t y = some m then some m else stripM m (keep t x)) := by
  cases t with
  | some z =>
    by_contra h
    exact hn (by simp [term,show (x,y) ≠ z from h])
  | none =>
    have h : stripM m x = stripM m y := by
      by_contra hh; exact hn (by simp [term,ideal,hh])
    simp only [keep,if_true,Option.getD,h]
    unfold stripM
    split <;> simp_all
lemma costpos (p : ℝ) (t : Tag k) : 0 ≤ cost p t := by
  cases t <;> simp only [cost] <;> positivity
end XC
open XC PrimeGaps PG246Weights
theorem solution (k N : ℕ) (δ θ ε M : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hm : 0 ≤ M) (hf : ∀ x, |F x| ≤ M) :
    let P := primeSet N δ θ ε
    let S := ∑ a ∈ gridAxis N δ θ ε, 1 / (a.totient : ℝ)
    let I := fun (m : Fin k) (p : ℝ) (x y : Option (Fin k)) =>
      if stripM m x = stripM m y then
        if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
      else 0
    |primeForm k N δ θ ε F - profileForm k N δ θ ε F I| ≤
      k * (2*M^2 * S^(k+1)) *
        ((∏ p : P, (1 + 3*((k:ℝ)+1)^2/((p.val:ℝ)-1)^2))-1) := by
  classical
  intro P S I
  let R := ⌊radius N δ θ ^ (1+ε)⌋₊
  let D := PG246Weights.domain k N δ θ ε
  let Q := fun (d : Fin k → ℕ) => ∏ i, (d i : ℝ)
  let H := fun (d : Fin k → ℕ) => ∏ i, ((d i).totient : ℝ)
  let f := fun (d : Fin k → ℕ) => F (WithLp.toLp 2 (fun i ↦ Real.log (d i) / Real.log (PG246Weights.radius N δ θ)))
  let dv := fun (u d : Fin k → ℕ) => ∀ i, u i ∣ d i
  have pos (d) (hd : d ∈ D) (i) : 0 < d i := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hd).1).1 i)).1
  have sqf (d) (hd : d ∈ D) (i) : Squarefree (d i) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_filter.mp hd).2.2.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
  have down (r) (hr : r ∈ D) (d) (hd : dv d r) : d ∈ D := by
    unfold D PG246Weights.domain PG246Weights.tuples at hr ⊢
    obtain ⟨hr, hc, hsq⟩ := mem_filter.mp hr
    obtain ⟨hp, hb⟩ := mem_filter.mp hr
    have hdr : ∏ i, d i ∣ ∏ i, r i := prod_dvd_prod_of_dvd _ _ fun i _ => hd i
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdr).trans hb⟩,
      hc.coprime_dvd_left hdr, hsq.squarefree_of_dvd hdr⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd i) hi.1, (Nat.le_of_dvd hi.1 (hd i)).trans hi.2⟩
  have sq (d) (hd : d ∈ D) : Squarefree (∏ i, d i) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_filter.mp hd).2.2
  have incl (d) (hd : d ∈ D) (i) : d i ∈ (Icc 1 R).filter (fun n => n.Coprime (W N)) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    obtain ⟨hd,hc,_⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i,
      hc.coprime_dvd_left (dvd_prod_of_mem d (mem_univ i))⟩
  have hs (d) (hd : d ∈ D) (i) : (d i).primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hb,hc⟩ := mem_filter.mp (incl d hd i)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd (pos d hd i) hpd).trans (mem_Icc.mp hb).2⟩,
      hc.coprime_dvd_left hpd⟩,hpr⟩
  have pr (p : P) := (mem_filter.mp p.property).2
  have cp (p : P) := (mem_filter.mp (mem_filter.mp p.property).1).2
  let c := fun d (p : P) => shade (k := k) d p.val
  let wgt := fun p : P => (p.val : ℝ)
  have recd (d) (hd : d ∈ D) : make (c d) = d := make_eq pr d (sq d hd) (hs d hd)
  have inj : Set.InjOn c D := by
    intro a ha b hb he
    exact (recd a ha).symm.trans ((congrArg make he).trans (recd b hb))
  have subc (d) (hd : d ∈ D) (a : P → Col k) (ha : ∀ i, a i ∈ choices (c d i)) :
      make a ∈ D ∧ dv (make a) d ∧ c (make a) = a := by
    have h := submake pr a (c d) ha
    rw [recd d hd] at h
    have hD := down d hd _ h
    refine ⟨hD,h,?_⟩
    funext p
    have he (i) : c (make a) p = some i ↔ a p = some i :=
      (rep _ (sq _ hD) _ (pr p) i).trans (make_dvd pr _ _ _)
    cases ht : a p with
    | some i => exact (he i).mpr ht
    | none =>
      cases hx : c (make a) p with
      | none => rfl
      | some i => exact (by have := (he i).mp hx; simp [ht] at this)
  let A := gridAxis N δ θ ε
  let G := Fintype.piFinset (fun _ : Fin k => A)
  let T := (univ : Finset (P → Tag k)).erase (fun _ => none)
  let C := fun t : P → Tag k => ∏ p : P, cost (p.val:ℝ) (t p)
  have hc (t) : 0 ≤ C t := prod_nonneg fun p _ => costpos _ _
  have costs : (∑ t ∈ T, C t) = (∏ p : P, (1 + 3*((k:ℝ)+1)^2/((p.val:ℝ)-1)^2))-1 := by
    unfold T
    rw [sum_erase_eq_sub (mem_univ _)]
    have hh := prod_univ_sum (fun _ : P => (univ : Finset (Tag k))) (fun p j => cost (p.val:ℝ) j)
    rw [Fintype.piFinset_univ] at hh
    unfold C
    rw [← hh]
    congr 1
    · refine prod_congr rfl fun p _ => ?_
      rw [Fintype.sum_option]
      simp [cost,Col,Fintype.card_prod]
      <;> ring
    · simp [cost]
  have mass : (∑ u ∈ G ×ˢ A, (1 / H u.1) * (1 / (u.2.totient:ℝ))) = S^(k+1) := by
    have hh := prod_univ_sum (fun _ : Fin k => A) (fun _ n => 1 / (n.totient:ℝ))
    have hg : (∑ r ∈ G, 1 / H r) = S^k := by
      symm
      simpa only [prod_const,card_univ,Fintype.card_fin,prod_div_distrib,one_pow,prod_const_one,G,H,S,A] using hh
    rw [sum_product]
    simp only [← mul_sum,← sum_mul,hg,pow_succ]
    <;> rfl
  rw [Gaps246.prime_kernel_expansion,← costs]
  unfold profileForm
  dsimp only
  rw [← sum_sub_distrib,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have outer (m : Fin k) :
      |(∑ r ∈ D, ∑ s ∈ D, pairProfile N δ θ ε m F r s *
        ∏ p : P, primeKernel m p.val (c r p) (c s p)) -
       (∑ r ∈ D, ∑ s ∈ D, pairProfile N δ θ ε m F r s *
        ∏ p : P, I m p.val (c r p) (c s p))| ≤ 2*M^2*S^(k+1) * ∑ t ∈ T, C t := by
    let B := fun u : (Fin k → ℕ) × (Fin k → ℕ) => pairProfile N δ θ ε m F u.1 u.2
    let L := fun (t : P → Tag k) (u : (Fin k → ℕ) × (Fin k → ℕ)) =>
      ∏ p : P, term m p.val (c u.1 p) (c u.2 p) (t p)
    have expand (r s : Fin k → ℕ) :
        pairProfile N δ θ ε m F r s * (∏ p : P, primeKernel m p.val (c r p) (c s p)) -
        pairProfile N δ θ ε m F r s * (∏ p : P, I m p.val (c r p) (c s p)) =
        ∑ t ∈ T, B (r,s) * L t (r,s) := by
      rw [← mul_sub,← mul_sum]
      apply congrArg (pairProfile N δ θ ε m F r s * ·)
      unfold T L
      rw [sum_erase_eq_sub (mem_univ _)]
      have hh := prod_univ_sum (fun _ : P => (univ : Finset (Tag k)))
        (fun p j => term m p.val (c r p) (c s p) j)
      rw [Fintype.piFinset_univ] at hh
      rw [← hh]
      congr 1
      · refine prod_congr rfl fun p _ => ?_
        rw [Fintype.sum_option]
        simp [term]
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib,expand]
    rw [← sum_product (s := D) (t := D) (f := fun u => ∑ t ∈ T, B u * L t u),sum_comm,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    let E := (D ×ˢ D).filter (fun u => L t u ≠ 0)
    let cut := fun r => make (fun p => keep (t p) (c r p))
    have cutH (r) (hr : r ∈ D) : cut r ∈ D ∧ c (cut r) = fun p => keep (t p) (c r p) := by
      have hh := subc r hr (fun p => keep (t p) (c r p)) (by
        intro p; unfold keep; split <;> simp [choices])
      exact ⟨hh.1,hh.2.2⟩
    let J := fun u : (Fin k → ℕ) × (Fin k → ℕ) => (cut u.1,cut u.2 m)
    have recov (u) (hu : u ∈ E) (p : P) :
        (c u.1 p,c u.2 p) = (t p).getD (c (J u).1 p,
          if p.val ∣ (J u).2 then some m else stripM m (c (J u).1 p)) := by
      obtain ⟨hu,hn⟩ := mem_filter.mp hu
      obtain ⟨hr,ht⟩ := mem_product.mp hu
      have h := recover m p.val (c u.1 p) (c u.2 p) (t p)
        (fun he => hn (prod_eq_zero (mem_univ p) he))
      have hy : c (cut u.2) p = some m ↔ p.val ∣ cut u.2 m :=
        rep _ (sq _ (cutH _ ht).1) _ (pr p) m
      simp only [J,← hy,(cutH _ ht).2,(cutH _ hr).2]
      exact h
    have ji : Set.InjOn J E := by
      intro u hu v hv e
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hu).1
      obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hv).1
      have eq (p) : (c u.1 p,c u.2 p) = (c v.1 p,c v.2 p) := by
        rw [recov u hu p,recov v hv p,e]
      exact Prod.ext (inj ha hd (funext fun p => (Prod.mk.inj (eq p)).1))
        (inj hb he (funext fun p => (Prod.mk.inj (eq p)).2))
    have sub : E.image J ⊆ G ×ˢ A := by
      intro q hq
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hu).1
      exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (incl _ (cutH _ ha).1),incl _ (cutH _ hb).1 m⟩
    let Wt := fun v : (Fin k → ℕ) × ℕ => 2*M^2 * ((1/H v.1)*(1/(v.2.totient:ℝ))) * C t
    have point (u) (hu : u ∈ E) : |B u * L t u| ≤ Wt (J u) := by
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hu).1
      have hbnd : |B u| ≤ 2*M^2 := by
        unfold B pairProfile
        split
        · rw [abs_mul,abs_mul]
          have h1 : |profileVal N δ θ F u.1| ≤ M := hf _
          have h2 : |profileVal N δ θ F u.2| ≤ M := hf _
          have h3 : |(if shortTest N δ θ ε m u.2 then 1 else 2 : ℝ)| ≤ 2 := by split <;> norm_num
          calc
            _ ≤ M * (2*M) := by gcongr
            _ = _ := by ring
        · rw [abs_zero]; positivity
      rw [abs_mul]
      unfold Wt
      rw [mul_assoc]
      refine mul_le_mul hbnd ?_ (abs_nonneg _) (by positivity)
      have hr := (cutH _ ha).1
      have hs' := (cutH _ hb).1
      have hx : H (J u).1 = ∏ p : P, localPhi p.val (keep (t p) (c u.1 p)) := by
        rw [show (J u).1 = cut u.1 from rfl]
        unfold H
        rw [heq pr _ (sq _ hr) (hs _ hr)]
        exact prod_congr rfl fun p _ => by rw [← congrFun (cutH _ ha).2 p]; rfl
      have hy : ((J u).2.totient:ℝ) = ∏ p : P, if keep (t p) (c u.2 p) = some m then (p.val:ℝ)-1 else 1 := by
        rw [show (J u).2 = cut u.2 m from rfl,phiEntry pr _ (sq _ hs') (hs _ hs')]
        exact prod_congr rfl fun p _ => by rw [← congrFun (cutH _ hb).2 p]
      unfold L C
      rw [hx,hy,Finset.abs_prod]
      have hp (p : P) : (2:ℝ) ≤ p.val := by exact_mod_cast (pr p).two_le
      simpa only [prod_mul_distrib,prod_div_distrib,prod_const_one] using
        (prod_le_prod (s := (univ : Finset P)) (fun p _ => abs_nonneg (term m p.val (c u.1 p) (c u.2 p) (t p)))
          (fun p _ => bound m _ (hp p) (c u.1 p) (c u.2 p) (t p)))
    calc
      _ ≤ ∑ u ∈ D ×ˢ D, |B u * L t u| := abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ E, |B u * L t u| := by
        symm; unfold E; rw [sum_filter]
        exact sum_congr rfl fun u _ => by by_cases h : L t u = 0 <;> simp [h]
      _ ≤ ∑ u ∈ E, Wt (J u) := sum_le_sum point
      _ = ∑ v ∈ E.image J, Wt v := (sum_image ji).symm
      _ ≤ ∑ v ∈ G ×ˢ A, Wt v := sum_le_sum_of_subset_of_nonneg sub (by
        intro v _ _; unfold Wt H; have := hc t; positivity)
      _ = _ := by unfold Wt; rw [← sum_mul,← mul_sum,mass]
  exact (sum_le_sum (fun m _ => outer m)).trans_eq (by simp [nsmul_eq_mul])

end
