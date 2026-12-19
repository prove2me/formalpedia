-- Prove2me | solution 1 for Gaps246.prime_kernel_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:40:09.978948+00:00
-- url     : https://prove2.me/submissions/b730e9bc-1690-48d2-a744-1f06f682f529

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
noncomputable section
def sel (m : Fin k) (p : ℝ) (x : Col k) :=
  if x = some m then (0:ℝ) else if x = none then 1 else -p
def dn (p : ℝ) : Col k → Col k → ℝ
  | none, none => 1
  | some i, some j => if i=j then 1/(p-1) else 0
  | _,_ => 1/(p-1)
def bit (m : Fin k) (p : ℝ) (x y : Col k) := sel m p x * sel m p y * dn p x y
lemma bitSum (m : Fin k) (p : ℝ) (x y : Col k) :
    (∑ i ∈ choices x, ∑ j ∈ choices y, bit m p i j) =
      rawKernel p (stripM m x) (stripM m y) := by
  cases x <;> cases y <;> simp [choices,bit,sel,dn,stripM,rawKernel]
  all_goals split_ifs <;> simp_all [rawKernel] <;> ring

def U (d : Fin k → ℕ) := ∏ i, (μ (d i):ℝ) * (d i)
def V (m : Fin k) (d : Fin k → ℕ) := if d m = 1 then U d else 0
lemma ueq (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P) :
    U d = ∏ p : P, if shade d p.val = none then (1:ℝ) else -(p.val:ℝ) := by
  have h (i) : (μ (d i):ℝ) * (d i) =
      ∏ p : P, if shade d p.val = some i then -(p.val:ℝ) else 1 := by
    have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
    have hh := factor P pr (d i) (Nat.pos_of_ne_zero sq.ne_zero) (hs i) (fun p => -(p:ℝ))
    refine Eq.trans ?_ (hh.trans (prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p)]))
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors sq,Int.cast_prod]
    conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree sq,Nat.cast_prod]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    simp
  unfold U
  simp_rw [h]
  rw [Finset.prod_comm (s := (univ : Finset (Fin k)))]
  refine prod_congr rfl fun p _ => ?_
  cases shade d p.val <;> simp
lemma veq (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P) (m : Fin k) :
    V m d = ∏ p : P, sel m p.val (shade d p.val) := by
  unfold V
  split
  · rename_i h
    rw [ueq pr d hd hs]
    refine prod_congr rfl fun p _ => ?_
    have hn : shade d p.val ≠ some m := fun e => (pr p).not_dvd_one
      (h ▸ (rep d hd _ (pr p) m).mp e)
    simp only [sel,if_neg hn]
  · rename_i h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
    have hP := hs m (Nat.mem_primeFactors.mpr ⟨hp,hpd,
      (hd.squarefree_of_dvd (dvd_prod_of_mem _ (mem_univ m))).ne_zero⟩)
    symm
    refine prod_eq_zero (mem_univ (⟨p,hP⟩ : P)) ?_
    change sel m p (shade d p) = 0
    simp [sel,(rep d hd _ hp m).mpr hpd]

lemma compatible (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P)
    (e : Fin k → ℕ) (he : Squarefree (∏ i, e i))
    (ht : ∀ i, (e i).primeFactors ⊆ P)
    (m : ℕ) (hc : ∀ p : P, p.val.Coprime m)
    (hne : (∏ p : P, dn p.val (shade d p.val) (shade e p.val)) ≠ 0) :
    Pairwise (Function.onFun Nat.Coprime
       (Fin.cons m (fun i ↦ Nat.lcm (d i) (e i)) : Fin (k+1) → ℕ)) := by
  let f : Fin (k+1) → ℕ := Fin.cons m (fun i ↦ Nat.lcm (d i) (e i))
  intro a b hab
  change (f a).Coprime (f b)
  by_contra hnc
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hnc
  have hpa := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb := hpg.trans (Nat.gcd_dvd_right _ _)
  have splitp (i : Fin k) (h : p ∣ f i.succ) :
      p ∈ P ∧ (shade d p = some i ∨ shade e p = some i) := by
    simp only [f,Fin.cons_succ] at h
    rw [rep d hd p hp,rep e he p hp]
    have hor := hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _))
    refine ⟨?_,hor⟩
    rcases hor with h1|h1
    · exact hs i (Nat.mem_primeFactors.mpr ⟨hp,h1,(hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))).ne_zero⟩)
    · exact ht i (Nat.mem_primeFactors.mpr ⟨hp,h1,(he.squarefree_of_dvd (dvd_prod_of_mem e (mem_univ i))).ne_zero⟩)
  have h0 (i : Fin k) (h : p ∣ f i.succ) (hz : p ∣ f 0) : False := by
    have hpm : p ∣ m := by simpa [f] using hz
    exact hp.one_lt.ne' ((hc ⟨p,(splitp i h).1⟩).eq_one_of_dvd hpm)
  rcases Fin.eq_zero_or_eq_succ a with ha|⟨i,ha⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with hb|⟨j,hb⟩ <;> subst a <;> subst b
  · exact hab rfl
  · exact h0 j hpb hpa
  · exact h0 i hpa hpb
  · obtain ⟨hP,hi⟩ := splitp i hpa
    have hj := (splitp j hpb).2
    have hij : i ≠ j := fun h => hab (by rw [h])
    apply hne
    refine prod_eq_zero (mem_univ (⟨p,hP⟩ : P)) ?_
    change dn (p:ℝ) (shade d p) (shade e p) = 0
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact (hij (Option.some.inj (hi.symm.trans hj))).elim
    · simp [hi,hj,dn,hij]
    · simp [hi,hj,dn,hij.symm]
    · exact (hij (Option.some.inj (hi.symm.trans hj))).elim
lemma dd (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P)
    (e : Fin k → ℕ) (he : Squarefree (∏ i, e i)) (ht : ∀ i, (e i).primeFactors ⊆ P)
    (N : ℕ) (hc : ∀ p : P, p.val.Coprime (W N)) :
    pairDensity N d e = ∏ p : P, dn p.val (shade d p.val) (shade e p.val) := by
  classical
  let L := fun i => Nat.lcm (d i) (e i)
  let A := ∏ i, L i
  let Z := W N
  have pos : 0 < A := prod_pos fun i _ => Nat.lcm_pos
    (Nat.pos_of_ne_zero (hd.squarefree_of_dvd (dvd_prod_of_mem _ (mem_univ i))).ne_zero)
    (Nat.pos_of_ne_zero (he.squarefree_of_dvd (dvd_prod_of_mem _ (mem_univ i))).ne_zero)
  have iff (p : ℕ) (hp : p.Prime) : p ∣ A ↔ shade d p ≠ none ∨ shade e p ≠ none := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff L).mp h
      rcases hp.dvd_mul.mp (hi.trans (Nat.lcm_dvd_mul _ _)) with h|h
      · exact Or.inl (by simp [(rep d hd p hp i).mpr h])
      · exact Or.inr (by simp [(rep e he p hp i).mpr h])
    · rintro (h|h)
      · cases h1 : shade d p with
        | none => contradiction
        | some i => exact ((rep d hd p hp i).mp h1).trans ((Nat.dvd_lcm_left _ _).trans (dvd_prod_of_mem L (mem_univ i)))
      · cases h1 : shade e p with
        | none => contradiction
        | some i => exact ((rep e he p hp i).mp h1).trans ((Nat.dvd_lcm_right _ _).trans (dvd_prod_of_mem L (mem_univ i)))
  unfold pairDensity
  split
  · rename_i good
    have cop (i j) (h : i ≠ j) : (L i).Coprime (L j) := by
      simpa [Function.onFun,L] using good (show i.succ ≠ j.succ from fun eq => h (Fin.succ_injective _ eq))
    have hZA : Z.Coprime A := Nat.Coprime.prod_right fun i _ => by
      simpa [Function.onFun,L,Z] using good (show (0:Fin (k+1)) ≠ i.succ from (Fin.succ_ne_zero i).symm)
    have hprod : ∏ p ∈ A.primeFactors, p = A := by
      refine Nat.dvd_antisymm A.prod_primeFactors_dvd ?_
      have hl (i) : L i ∣ ∏ p ∈ A.primeFactors, p := by
        have hli : L i ∣ A := dvd_prod_of_mem L (mem_univ i)
        apply Nat.lcm_dvd
        · have hs' := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
          exact (Nat.prod_primeFactors_of_squarefree hs' ▸
            prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono ((Nat.dvd_lcm_left _ _).trans hli) pos.ne') :
            d i ∣ ∏ p ∈ A.primeFactors, p)
        · have hs' := he.squarefree_of_dvd (dvd_prod_of_mem e (mem_univ i))
          rw [← Nat.prod_primeFactors_of_squarefree hs']
          exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono ((Nat.dvd_lcm_right _ _).trans hli) pos.ne')
      suffices h : ∀ s : Finset (Fin k), (∏ i ∈ s, L i) ∣ (∏ p ∈ A.primeFactors,p) from h _
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi]
        exact (Nat.Coprime.prod_right (fun j hj => cop i j (by rintro rfl; contradiction))).mul_dvd_of_dvd_of_dvd (hl i) ih
    have subP : A.primeFactors ⊆ P := by
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      obtain ⟨i,_,hi⟩ := (h.prime.dvd_finsetProd_iff L).mp (Nat.dvd_of_mem_primeFactors hp)
      rcases h.dvd_mul.mp (hi.trans (Nat.lcm_dvd_mul _ _)) with h1|h1
      · exact hs i (Nat.mem_primeFactors.mpr ⟨h,h1,(hd.squarefree_of_dvd (dvd_prod_of_mem _ (mem_univ i))).ne_zero⟩)
      · exact ht i (Nat.mem_primeFactors.mpr ⟨h,h1,(he.squarefree_of_dvd (dvd_prod_of_mem _ (mem_univ i))).ne_zero⟩)
    have hv : (A.totient:ℝ) = ∏ p : P, if p.val ∣ A then (p.val:ℝ)-1 else 1 := by
      rw [Nat.totient_eq_div_primeFactors_mul,hprod,Nat.div_self pos,one_mul,Nat.cast_prod]
      refine Eq.trans ?_ (factor P pr A pos subP (fun p => (p:ℝ)-1))
      exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    change (Z.totient:ℝ) / ((Z*A).totient:ℝ) = _
    have hz : (Z.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (show 0 < Z from W_pos)).ne'
    rw [Nat.totient_mul hZA,Nat.cast_mul,show (Z.totient:ℝ) / ((Z.totient:ℝ)*A.totient) = 1/(A.totient:ℝ) from by
      rw [← mul_div_mul_left (1:ℝ) (A.totient:ℝ) hz,mul_one]]
    rw [hv]
    conv_lhs => lhs; rw [← prod_const_one (s := (univ : Finset P))]
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [iff p.val (pr p)]
    cases h1 : shade d p.val <;> cases h2 : shade e p.val <;> simp [dn]
    rename_i i j
    have hdi := ((rep d hd _ (pr p) i).mp h1).trans (Nat.dvd_lcm_left (d i) (e i))
    have hej := ((rep e he _ (pr p) j).mp h2).trans (Nat.dvd_lcm_right (d j) (e j))
    have hij : i = j := by
      by_contra hn
      exact (pr p).one_lt.ne' (((cop i j hn).coprime_dvd_left hdi).eq_one_of_dvd hej)
    simp [hij]
  · rename_i bad
    exact (not_ne_iff.mp (mt (compatible pr d hd hs e he ht _ hc) bad)).symm
end
variable {α : Type} [DecidableEq α]
lemma fourflip (s : Finset α) (f : α → α → α → α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ s, ∑ y ∈ s, f a b x y) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ a ∈ s, ∑ b ∈ s, f a b x y := by
  simpa only [sum_product] using (sum_comm (s := s ×ˢ s) (t := s ×ˢ s)
    (f := fun a b => f a.1 a.2 b.1 b.2))
end XC
open XC PrimeGaps PG246Weights
open scoped PrimeGaps.sieveModulus
theorem solution (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    primeForm k N δ θ ε F = profileForm k N δ θ ε F primeKernel := by
  classical
  let R := ⌊radius N δ θ ^ (1+ε)⌋₊
  let P := primeSet N δ θ ε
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
  have reindex (d) (hd : d ∈ D) (f' : (P → Col k) → ℝ) :
      (∑ a ∈ D with dv a d, f' (c a)) =
        ∑ x ∈ Fintype.piFinset (fun p => choices (c d p)), f' x := by
    refine sum_bij (fun a _ => c a) ?_ ?_ ?_ (by intros; rfl)
    · intro a ha
      obtain ⟨ha,hv⟩ := mem_filter.mp ha
      apply Fintype.mem_piFinset.mpr
      intro p
      cases he : c a p with
      | none => simp [choices]
      | some i =>
        have hj := (rep a (sq _ ha) _ (pr p) i).mp he
        have h : c d p = some i := (rep d (sq _ hd) _ (pr p) i).mpr (hj.trans (hv i))
        simp [h,choices]
    · exact fun a ha b hb => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
    · intro a ha
      obtain ⟨h1,h2,h3⟩ := subc d hd a (Fintype.mem_piFinset.mp ha)
      exact ⟨_,mem_filter.mpr ⟨h1,h2⟩,h3⟩
  unfold primeForm profileForm
  dsimp only
  refine sum_congr rfl fun m _ => ?_
  let C := shortTest N δ θ ε m
  let x := fun r => (1 / H r) * f r
  let a := fun r => if C r then x r else 0
  let b := fun r => 2*x r - a r
  let L := retained N δ θ ε m F
  let T := shortDomain N δ θ ε m
  let E := primeDomain N δ θ ε m
  let l := fun d => if d ∈ T then L d else 0
  let q := fun d => if d ∈ E then 2 * lambdaEps k N δ θ ε F d - l d else 0
  let z := fun d r => if dv d r then a r else 0
  let y := fun d r => if dv d r then b r else 0
  have lh (d) (hd : d ∈ D) : l d = V m d * ∑ r ∈ D, z d r := by
    have eq : L d = U d * ∑ r ∈ D, z d r := by
      unfold L retained partialCoeff
      congr 1
      simp only [sum_filter,z,a]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : C r
      · simp [C,shortTest] at h
        simp [h,C,shortTest,dv,x,H,f]
      · simp [C,shortTest] at h
        simp [not_le.mpr h,C,shortTest,dv]
    unfold l V
    split
    · rename_i h
      rw [if_pos (mem_filter.mp (mem_filter.mp h).1).2,eq]
    · rename_i h
      split
      · rename_i hm
        rw [sum_eq_zero, mul_zero]
        intro r hr
        unfold z a
        split
        · rename_i hv
          rw [if_neg]
          intro hC
          apply h
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,?_⟩
          rw [← mul_prod_erase _ _ (mem_univ m),hm,Nat.cast_one,one_mul]
          exact le_trans (prod_le_prod (by intros; positivity) (fun i _ =>
            Nat.cast_le.mpr (Nat.le_of_dvd (pos r hr i) (hv i)))) hC
        · rfl
      · rw [zero_mul]
  have qh (d) (hd : d ∈ D) : q d = V m d * ∑ r ∈ D, y d r := by
    unfold q
    by_cases h : d m = 1
    · rw [if_pos (show d ∈ E from mem_filter.mpr ⟨hd,h⟩),lh d hd]
      have hL : lambdaEps k N δ θ ε F d = U d * ∑ r ∈ D with dv d r, x r := rfl
      rw [hL,show V m d = U d from if_pos h,sum_filter]
      have yy (r) : y d r = 2 * (if dv d r then x r else 0) - z d r := by
        unfold y z b
        split <;> ring
      simp_rw [yy]
      rw [sum_sub_distrib,← mul_sum]
      ring
    · rw [if_neg (show d ∉ E from fun he => h (mem_filter.mp he).2)]
      simp [V,h]
  let B := fun d e => V m d * V m e * pairDensity N d e
  let K := fun (u v : P → Col k) => ∏ p : P, bit m p.val (u p) (v p)
  have ex (r) (hr : r ∈ D) (s) (hs' : s ∈ D) :
      (∑ d ∈ D with dv d r, ∑ e ∈ D with dv e s, B d e) =
      ∏ p : P, rawKernel p.val (stripM m (c r p)) (stripM m (c s p)) := by
    have be (d) (hd : d ∈ D) (e) (he : e ∈ D) : B d e = K (c d) (c e) := by
      unfold B K bit
      rw [veq pr d (sq _ hd) (hs _ hd),veq pr e (sq _ he) (hs _ he),
        dd pr d (sq _ hd) (hs _ hd) e (sq _ he) (hs _ he) N cp,prod_mul_distrib,prod_mul_distrib]
    refine Eq.trans (b := ∑ d ∈ D with dv d r, ∑ e ∈ D with dv e s, K (c d) (c e))
      (sum_congr rfl fun d hd => sum_congr rfl fun e he => be d (mem_filter.mp hd).1 e (mem_filter.mp he).1) ?_
    rw [reindex r hr (fun u => ∑ e ∈ D with dv e s, K u (c e))]
    have rk (u) := reindex s hs' (K u)
    simp_rw [rk]
    unfold K
    have aux (u : P → Col k) := prod_univ_sum (fun p => choices (c s p)) (fun p j => bit m p.val (u p) j)
    simp_rw [← aux]
    rw [← prod_univ_sum (fun p => choices (c r p)) (fun p j => ∑ t ∈ choices (c s p), bit m p.val j t)]
    exact prod_congr rfl fun p _ => bitSum _ _ _ _
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, l d * q e * pairDensity N d e := by
      unfold shortDomain primeDomain pairCoeff
      simp only [sum_filter]
      refine sum_congr rfl fun d hd => ?_
      by_cases ht : d ∈ T
      · have hm := (mem_filter.mp (mem_filter.mp ht).1).2
        have hb := (mem_filter.mp ht).2
        rw [if_pos hm,if_pos hb]
        refine sum_congr rfl fun e he => ?_
        by_cases h : e m = 1
        · rw [if_pos h,show q e = _ from if_pos (show e ∈ E from mem_filter.mpr ⟨he,h⟩),
            show l d = L d from if_pos ht]
        · rw [if_neg h,show q e = 0 from if_neg (show e ∉ E from fun hh => h (mem_filter.mp hh).2)]
          ring
      · rw [show l d = 0 from if_neg ht]
        simp only [zero_mul,sum_const_zero]
        split
        · rename_i hm
          exact if_neg (fun hb => ht (mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,hb⟩))
        · rfl
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D, ∑ s ∈ D, (z d r * y e s) * B d e := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      rw [lh d hd,qh e he]
      simp only [← sum_mul,← mul_sum]
      unfold B
      ring
    _ = _ := by
      rw [fourflip]
      refine sum_congr rfl fun r hr => sum_congr rfl fun s ht => ?_
      let raw := ∏ p : P, rawKernel p.val (stripM m (c r p)) (stripM m (c s p))
      calc
        _ = a r * b s * raw := by
          unfold raw
          rw [← ex r hr s ht]
          simp only [mul_sum,sum_filter]
          refine sum_congr rfl fun d _ => ?_
          by_cases h : dv d r
          · simp only [z,if_pos h,mul_sum]
            refine sum_congr rfl fun e _ => ?_
            by_cases h' : dv e s <;> simp [y,h']
          · simp [z,h]
        _ = pairProfile N δ θ ε m F r s * (raw / (H r * H s)) := by
          change _ = (if C r then f r * ((if C s then 1 else 2) * f s) else 0) * _
          unfold b a x
          split_ifs <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
        _ = _ := by
          simp only [primeKernel,prod_div_distrib,prod_mul_distrib,localPhi]
          unfold H
          rw [heq pr r (sq _ hr) (hs _ hr),heq pr s (sq _ ht) (hs _ ht)]

end
