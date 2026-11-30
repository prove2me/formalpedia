-- Prove2me | solution 1 for GRH.exact_prime_dilation_cancellation_in_centered_balanced_factors
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T18:02:43.052237+00:00
-- url     : https://prove2.me/submissions/7b3d6b66-f51b-4bf3-87e6-ceb0bf4bd45d

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
import Theorems.hex_4c.hex_9e.Thm_GRH_balanced_moebius_product_coefficients_on_rough_multiples
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith

open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius
open scoped Classical

private theorem whole (q : ℕ) [NeZero q] (a : ZMod q) (p V N : ℕ)
    (hp : p.Prime) (ha : (p:ZMod q)=1) :
    (∑ n ∈ removed p V N, term a V n)=0 ∧
    (∑ n ∈ removed p V N, max (term a V n) 0)=mass a p V N ∧
    (∑ n ∈ removed p V N, max (-term a V n) 0)=mass a p V N ∧
    removed p V N ⊆ Ioc 0 N := by
  let B := bases p V N
  have baseMem {n : ℕ} (hn : n∈B) := mem_filter.mp (show n∈bases p V N from hn)
  have disj : Disjoint B (B.image (p*·)) := by
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨d,_,rfl⟩ := mem_image.mp hm
    exact (baseMem hn).2.2.1 (dvd_mul_right _ _)
  have flip (n : ℕ) (hn : n∈B) : term a V (p*n)= -term a V n := by
    obtain ⟨hi,pr⟩ := baseMem hn
    have eq := GRH.balanced_moebius_product_coefficients_on_rough_multiples.2.2 p V n hp pr (mem_Ioc.mp hi).1
    by_cases hit : (n:ZMod q)=a <;> simp [term,Nat.cast_mul,ha,hit,eq]
  have fold (f : ℝ → ℝ) : (∑ n ∈ removed p V N, f (term a V n)) =
      ∑ n ∈ B, (f (term a V n) + f (-term a V n)) := by
    change (∑ n ∈ B ∪ B.image (p*·), f (term a V n))=_
    rw [sum_union disj,sum_image (fun i _ j _ eq => Nat.eq_of_mul_eq_mul_left hp.pos eq),←sum_add_distrib]
    exact sum_congr rfl (fun n hn => by rw [flip n hn])
  have pos (x : ℝ) : max x 0 + max (-x) 0=|x| := by
    by_cases h : 0≤x
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
    · have h' := (not_le.mp h).le
      rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_add,abs_of_nonpos h']
  refine ⟨?_,?_,?_,?_⟩
  · simpa using fold id
  · simpa only [pos,mass,B] using fold (fun x => max x 0)
  · simpa only [pos,abs_neg,mass,B] using fold (fun x => max (-x) 0)
  · intro n hn
    rcases mem_union.mp hn with h | h
    · have hi := mem_Ioc.mp (baseMem h).1
      exact mem_Ioc.mpr ⟨by omega,hi.2.trans (Nat.div_le_self ..)⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      have hi := mem_Ioc.mp (baseMem hd).1
      exact mem_Ioc.mpr ⟨Nat.mul_pos hp.pos (by omega),(by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le hp.pos).mp hi.2)⟩

private theorem same (q : ℕ) [NeZero q] (a : ZMod q) (p u : ℕ)
    (hp : p.Prime) (ha : (p:ZMod q)=1) :
    centeredLong q a (u^2) u.sqrt u.sqrt = retained q a p u.sqrt (u^2) := by
  by_cases z : u=0
  · subst u
    simp [centeredLong,retained,longSum,bases,removed]
  have h1 := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero z)
  have h2 : u.sqrt*u.sqrt≤u^2 := by
    have v : u≤u^2 := by nlinarith only [Nat.pos_of_ne_zero z]
    simpa only [pow_two] using (Nat.sqrt_le' u).trans v
  have h := whole q a p u.sqrt (u^2) hp ha
  unfold centeredLong retained
  rw [GRH.balanced_moebius_product_coefficients_on_rough_multiples.1 q a (u^2) u.sqrt h1 h2]
  have eq := sum_sdiff h.2.2.2 (f:=term a u.sqrt)
  rw [h.1,add_zero] at eq
  rw [eq]

private theorem equiv : cofinal ↔ cofinalRetained := by
  constructor
  · intro h b
    obtain ⟨k,hk,row⟩ := h b
    obtain ⟨p,_,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (NeZero.ne (level k)) (Nat.coprime_one_left _)
    have ha : (p:ZMod (level k))=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
    refine ⟨k,hk,p,hp,ha,?_⟩
    intro a hu
    obtain ⟨C,hC,H⟩ := row a hu
    exact ⟨C,hC,fun u => (same _ a p u hp ha) ▸ H u⟩
  · intro h b
    obtain ⟨k,hk,p,hp,ha,row⟩ := h b
    refine ⟨k,hk,?_⟩
    intro a hu
    obtain ⟨C,hC,H⟩ := row a hu
    exact ⟨C,hC,fun u => (same _ a p u hp ha).symm ▸ H u⟩

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (p V N : ℕ), p.Prime → (p:ZMod q)=1 →
      (∑ n ∈ removed p V N, term a V n)=0 ∧
      (∑ n ∈ removed p V N, max (term a V n) 0)=mass a p V N ∧
      (∑ n ∈ removed p V N, max (-term a V n) 0)=mass a p V N ∧
      removed p V N ⊆ Ioc 0 N) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (p u : ℕ), p.Prime → (p:ZMod q)=1 →
      centeredLong q a (u^2) u.sqrt u.sqrt = retained q a p u.sqrt (u^2)) ∧
    (cofinal ↔ cofinalRetained) := by
  exact ⟨whole,same,equiv⟩
