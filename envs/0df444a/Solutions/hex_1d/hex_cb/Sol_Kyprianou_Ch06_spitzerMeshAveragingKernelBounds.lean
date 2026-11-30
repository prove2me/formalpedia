-- Prove2me | solution 1 for Kyprianou.Ch06.spitzerMeshAveragingKernelBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:35:10.192418+00:00
-- url     : https://prove2.me/submissions/2db092a2-8a33-4500-95c6-482c53b6f2a4

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
open Set
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Averaging positive mesh sizes in a dyadic interval yields a kernel
comparable to reciprocal time away from the origin. -/
theorem solution (a t : Real) (ha : 0<a) (ht : 0<t) :
    let k := ∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
      then ENNReal.ofReal (1/(n+1:Real)^2) else 0
    k ≤ ENNReal.ofReal (4*a/t) ∧
      (2*a≤t → ENNReal.ofReal (a/(2*t))≤k) := by
  classical
  dsimp only
  let k (n : Nat) : ENNReal := if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
    then ENNReal.ofReal (1/(n+1:Real)^2) else 0
  let m := Nat.floor (t/a)
  have hm : (m:Real)≤t/a := Nat.floor_le (div_nonneg ht.le ha.le)
  have hs (n : Nat) (hn : n∉Finset.range m) : k n=0 := by
    have hnm : m≤n := Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h))
    have hlt : t/a < (n+1:Real) := by
      have h := Nat.lt_floor_add_one (t/a)
      have h' : (m:Real)≤n := by exact_mod_cast hnm
      change t/a < (m:Real)+1 at h
      linarith
    exact if_neg (fun h => not_le_of_gt ((div_lt_iff₀ ha).mp hlt) h.1)
  have hK : ∑' n, k n = ∑ n ∈ Finset.range m, k n := tsum_eq_sum hs
  constructor
  · change (∑' n,k n) ≤ _
    rw [hK]
    have hbound (n : Nat) : k n ≤ ENNReal.ofReal ((2*a/t)^2) := by
      by_cases h : (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
      · rw [show k n=ENNReal.ofReal (1/(n+1:Real)^2) from if_pos h]
        apply ENNReal.ofReal_le_ofReal
        have hn : 0<(n+1:Real) := by positivity
        have he : 1/(n+1:Real)≤2*a/t := by
          apply (div_le_div_iff₀ hn ht).mpr
          simpa [mul_comm] using h.2
        have hh := pow_le_pow_left₀ (by positivity : 0≤1/(n+1:Real)) he 2
        simpa [div_pow] using hh
      · rw [show k n=0 from if_neg h]; exact bot_le
    calc
      _ ≤ ∑ _n ∈ Finset.range m, ENNReal.ofReal ((2*a/t)^2) := Finset.sum_le_sum fun n _ => hbound n
      _ = ENNReal.ofReal ((m:Real)*(2*a/t)^2) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      _ ≤ ENNReal.ofReal (4*a/t) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (t/a)*(2*a/t)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
          _ = _ := by field_simp; ring
  · intro hta
    change ENNReal.ofReal (a/(2*t)) ≤ ∑' n,k n
    let l := Nat.floor (t/(2*a))
    have hl : (l:Real)≤t/(2*a) := Nat.floor_le (by positivity)
    have hl1 : 1≤l := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ (by positivity : 0<2*a)).mpr (by linarith))
    have hlpos : 0<(l:Real) := by exact_mod_cast (show 0<l by omega)
    have hlt : t/(2*a) < (l:Real)+1 := Nat.lt_floor_add_one _
    have hbound (n : Nat) (hn : n∈Finset.Ico l (2*l)) :
        ENNReal.ofReal (1/(2*(l:Real))^2) ≤ k n := by
      have hn' := Finset.mem_Ico.mp hn
      have h1 : (l:Real)+1≤(n:Real)+1 := by exact_mod_cast Nat.succ_le_succ hn'.1
      have h2 : (n:Real)+1≤2*(l:Real) := by exact_mod_cast hn'.2
      have hleft : (n+1:Real)*a≤t := by
        have hll := (le_div_iff₀ (by positivity : 0<2*a)).mp hl
        nlinarith [mul_le_mul_of_nonneg_right h2 ha.le]
      have hright : t≤(n+1:Real)*(2*a) := by
        have hll := (div_lt_iff₀ (by positivity : 0<2*a)).mp hlt
        exact hll.le.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      rw [show k n=ENNReal.ofReal (1/(n+1:Real)^2) from if_pos ⟨hleft,hright⟩]
      apply ENNReal.ofReal_le_ofReal
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h2 2)
    calc
      _ ≤ ENNReal.ofReal ((l:Real)*(1/(2*(l:Real))^2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hll := (le_div_iff₀ (by positivity : 0<2*a)).mp hl
        have he : (l:Real)*(1/(2*(l:Real))^2)=1/(4*(l:Real)) := by field_simp; ring
        rw [he]
        apply (div_le_div_iff₀ (by positivity : 0<2*t) (by positivity : 0<4*(l:Real))).mpr
        nlinarith
      _ = ∑ _n ∈ Finset.Ico l (2*l), ENNReal.ofReal (1/(2*(l:Real))^2) := by
        rw [Finset.sum_const,Nat.card_Ico,show 2*l-l=l by omega,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg l)]
      _ ≤ ∑ n ∈ Finset.Ico l (2*l), k n := Finset.sum_le_sum hbound
      _ ≤ ∑' n,k n := ENNReal.sum_le_tsum _
