-- Prove2me | solution 1 for Gaps246.squarefree_grid_loss
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T08:02:19.545506+00:00
-- url     : https://prove2.me/submissions/d0089286-e295-438a-8436-94ae5739717b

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
set_option maxHeartbeats 4200000 in
theorem solution (k X q : ℕ) (hq : 2 ≤ q) :
    let A := (Icc 1 X).filter (fun n => n.Coprime (primorial q))
    let S := ∑ a ∈ A, 1 / (a.totient : ℝ)
    let G := Fintype.piFinset (fun _ : Fin k => A)
    (∑ r ∈ G, ∑ a ∈ A, if Squarefree (a * ∏ i, r i) then (0:ℝ)
      else 1 / ((a.totient:ℝ) * ∏ i, ((r i).totient:ℝ))) ≤
      S^(k+1) * ((k:ℝ)+1)^2 * (2 / (q:ℝ)) := by
  classical
  intro A S G
  have hq0 : 0 < (q:ℝ) := by positivity
  have tel (Y : ℕ) (hy : q ≤ Y) :
      (∑ p ∈ Ioc q Y, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) = 1 / (q:ℝ) - 1 / (Y:ℝ) := by
    induction Y, hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [show Ioc q (y+1) = insert (y+1) (Ioc q y) by ext; simp; omega, sum_insert (by simp),ih]
      push_cast
      rw [add_sub_cancel_right]
      ring
  have htail : (∑ p ∈ Ioc q X, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) ≤ 1 / (q:ℝ) := by
    by_cases h : q ≤ X
    · rw [tel X h]; exact sub_le_self _ (by positivity)
    · rw [Ioc_eq_empty_of_le (by omega : X ≤ q), sum_empty]; positivity
  let T := Fintype.piFinset (fun _ : Fin (k+1) => A)
  let V := fun x : Fin (k+1) → ℕ => ∏ i, x i
  let H := fun x : Fin (k+1) → ℕ => ∏ i, ((x i).totient:ℝ)
  let B := fun d : ℕ => (∑ x ∈ T with d ∣ V x, 1 / H x)
  have pos (x) (hx : x ∈ T) (i) : 0 < x i :=
    (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).1
  have hp (x) (hx : x ∈ T) : 0 < H x :=
    prod_pos fun i _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr (pos x hx i))
  have mass : B 1 = S^(k+1) := by
    have hh := prod_univ_sum (fun _ : Fin (k+1) => A) (fun _ n => 1 / (n.totient:ℝ))
    symm
    simpa only [B,one_dvd,filter_true,prod_const,card_univ,Fintype.card_fin,
      prod_div_distrib,prod_const_one,one_pow,T,H,S] using hh
  have remove (p : ℕ) (hpr : p.Prime) (d : ℕ) :
      B (p*d) ≤ ((k:ℝ)+1) * (B d / ((p:ℝ)-1)) := by
    let E := T.filter (fun x => p*d ∣ V x)
    let R := fun i => E.filter (fun x => p ∣ x i)
    let cut := fun i (x : Fin (k+1) → ℕ) => Function.update x i (x i / p)
    have he (i) (x) (hx : x ∈ R i) : x i = p * cut i x i := by
      simp only [cut,Function.update_self]
      exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm
    have ho (i) (x) (j) (hj : j ≠ i) : cut i x j = x j := Function.update_of_ne hj _ _
    have hin (i) (x) (hx : x ∈ R i) : cut i x ∈ T ∧ d ∣ V (cut i x) := by
      obtain ⟨ht,hv⟩ := mem_filter.mp (mem_filter.mp hx).1
      constructor
      · refine Fintype.mem_piFinset.mpr fun j => ?_
        by_cases hj : j = i
        · subst j
          have hd : cut i x i ∣ x i := ⟨p,(he i x hx).trans (mul_comm _ _)⟩
          obtain ⟨hb,hc⟩ := mem_filter.mp (Fintype.mem_piFinset.mp ht i)
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (pos x ht i),
            (Nat.le_of_dvd (pos x ht i) hd).trans (mem_Icc.mp hb).2⟩,hc.coprime_dvd_left hd⟩
        · rw [ho i x j hj]; exact Fintype.mem_piFinset.mp ht j
      · have hv' : V x = p * V (cut i x) := by
          unfold V
          rw [← mul_prod_erase _ x (mem_univ i),← mul_prod_erase _ (cut i x) (mem_univ i),
            he i x hx,mul_assoc]
          congr 2
          exact prod_congr rfl fun j hj => (ho i x j (mem_erase.mp hj).1).symm
        rw [hv'] at hv
        exact (mul_dvd_mul_iff_left hpr.ne_zero).mp hv
    have hi (i) : (∑ x ∈ R i, 1 / H x) ≤ B d / ((p:ℝ)-1) := by
      have inj : Set.InjOn (cut i) (R i) := by
        intro x hx y hy e
        funext j
        by_cases hj : j = i
        · subst j; rw [he i x hx,he i y hy,e]
        · rw [← ho i x j hj,← ho i y j hj,e]
      have sub : (R i).image (cut i) ⊆ T.filter (fun x => d ∣ V x) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr (hin i x hx)
      have hpr' : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
      calc
        _ ≤ ∑ x ∈ R i, (1 / H (cut i x)) / ((p:ℝ)-1) := by
          refine sum_le_sum fun x hx => ?_
          have hh : ((p:ℝ)-1)*H (cut i x) ≤ H x := by
            unfold H
            rw [← mul_prod_erase _ (fun j => ((cut i x j).totient:ℝ)) (mem_univ i),
              ← mul_prod_erase _ (fun j => ((x j).totient:ℝ)) (mem_univ i),← mul_assoc]
            apply mul_le_mul _ _ (by positivity) (by positivity)
            · have u := Nat.totient_super_multiplicative p (cut i x i)
              rw [← he i x hx,Nat.totient_prime hpr] at u
              have v : ((p-1:ℕ):ℝ)*((cut i x i).totient:ℝ) ≤ ((x i).totient:ℝ) := by exact_mod_cast u
              rwa [Nat.cast_sub hpr.one_le,Nat.cast_one] at v
            · exact le_of_eq (prod_congr rfl fun j hj => by rw [ho i x j (mem_erase.mp hj).1])
          rw [div_div,mul_comm (H (cut i x))]
          exact one_div_le_one_div_of_le (mul_pos hpr' (hp _ (hin i x hx).1)) hh
        _ = (∑ y ∈ (R i).image (cut i), 1 / H y) / ((p:ℝ)-1) := by rw [sum_image inj,sum_div]
        _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub
          (fun y hy _ => (one_div_pos.mpr (hp y (mem_filter.mp hy).1)).le)) hpr'.le
    calc
      _ ≤ ∑ x ∈ E, ∑ i : Fin (k+1), if p ∣ x i then 1 / H x else 0 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨ht,hv⟩ := mem_filter.mp hx
        obtain ⟨i,hi,hpi⟩ := hpr.prime.exists_mem_finset_dvd ((dvd_mul_right p d).trans hv)
        exact (if_pos hpi : (if p ∣ x i then 1 / H x else 0) = _).symm.le.trans
          (single_le_sum (f := fun j => if p ∣ x j then 1 / H x else 0)
          (fun j _ => by split; exact (one_div_pos.mpr (hp _ ht)).le; exact le_rfl) hi)
      _ ≤ ∑ _i : Fin (k+1), B d / ((p:ℝ)-1) := by
        rw [sum_comm]
        exact sum_le_sum fun i _ => by rw [← sum_filter]; exact hi i
      _ = _ := by simp [nsmul_eq_mul]
  let P := (Ioc q X).filter Nat.Prime
  have hs : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  let Z := S^(k+1)*((k:ℝ)+1)^2
  have hz : 0 ≤ Z := by unfold Z; positivity
  have point (p) (h : p ∈ P) :
      B (p*p) ≤ Z * (2 * (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) := by
    obtain ⟨hb,hpr⟩ := mem_filter.mp h
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have h3 : 0 < (p:ℝ)-1 := by linarith
    have h4 : 0 < (p:ℝ) := by linarith
    have h1 := remove p hpr 1
    rw [mul_one,mass] at h1
    refine (remove p hpr p).trans ?_
    calc
      _ ≤ ((k:ℝ)+1)*((((k:ℝ)+1)*(S^(k+1)/((p:ℝ)-1)))/((p:ℝ)-1)) := by gcongr
      _ = Z * (1 / ((p:ℝ)-1)^2) := by unfold Z; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by field_simp; nlinarith) hz
  let L := fun x => if Squarefree (V x) then (0:ℝ) else 1/H x
  have tot : (∑ x ∈ T, L x) ≤ Z * (2 / (q:ℝ)) := by
    calc
      _ ≤ ∑ x ∈ T, ∑ p ∈ P, if p*p ∣ V x then 1 / H x else 0 := by
        refine sum_le_sum fun x hx => ?_
        have hnn (p : ℕ) (_ : p ∈ P) : 0 ≤ (if p*p ∣ V x then 1/H x else 0) := by
          split; exact (one_div_pos.mpr (hp _ hx)).le; exact le_rfl
        unfold L
        split
        · exact sum_nonneg hnn
        · rename_i h
          rw [Nat.squarefree_iff_prime_squarefree] at h
          push Not at h
          obtain ⟨p,hpr,hpp⟩ := h
          obtain ⟨i,_,hd⟩ := hpr.prime.exists_mem_finset_dvd ((dvd_mul_right p p).trans hpp)
          obtain ⟨hb,hc⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hx i)
          have hm : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge
            (fun he => hpr.one_lt.ne' ((hc.coprime_dvd_left hd).eq_one_of_dvd
              (hpr.dvd_primorial_iff.mpr he))),
            (Nat.le_of_dvd (pos _ hx i) hd).trans (mem_Icc.mp hb).2⟩,hpr⟩
          simpa only [if_pos hpp] using single_le_sum hnn hm
      _ = ∑ p ∈ P, B (p*p) := by rw [sum_comm]; simp only [B,sum_filter]
      _ ≤ ∑ p ∈ P, Z * (2 * (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) := sum_le_sum point
      _ ≤ _ := by
        rw [← mul_sum,← mul_sum]
        apply mul_le_mul_of_nonneg_left _ hz
        rw [show (2:ℝ)/q = 2*(1/q) by ring]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) htail
        intro p hp' _
        have hh := (mem_Ioc.mp hp').1
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  refine le_trans (le_of_eq ?_) tot
  rw [← sum_product (s := G) (t := A) (f := fun u =>
    if Squarefree (u.2 * ∏ i, u.1 i) then (0:ℝ) else
      1 / ((u.2.totient:ℝ) * ∏ i, ((u.1 i).totient:ℝ)))]
  let J := fun u : (Fin k → ℕ) × ℕ => (Fin.cons u.2 u.1 : Fin (k+1) → ℕ)
  refine sum_bij (fun u _ => J u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hr,ha⟩ := mem_product.mp hu
    refine Fintype.mem_piFinset.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simpa [J] using ha
    | succ i => simpa [J] using Fintype.mem_piFinset.mp hr i
  · intro u _ v _ h
    exact Prod.ext (funext fun i => by simpa [J] using congrFun h i.succ)
      (by simpa [J] using congrFun h 0)
  · intro x hx
    refine ⟨(fun i => x i.succ,x 0),mem_product.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => Fintype.mem_piFinset.mp hx i.succ),Fintype.mem_piFinset.mp hx 0⟩,?_⟩
    funext i; cases i using Fin.cases <;> simp [J]
  · intro u _
    simp only [L,V,H,J,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
