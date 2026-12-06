-- Prove2me | solution 1 for ssc_set_cover_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:41:16.615216+00:00
-- url     : https://prove2.me/submissions/caa6a281-a923-4b74-ba19-cb72a93d0f90

import Definitions.hex_42.hex_aa.Def_SscCoverTimeClaim
import Theorems.hex_3b.hex_35.Thm_ssc_set_cover_machine_budget
import Theorems.hex_e8.hex_57.Thm_ssc_set_cover_sparse_stream
import Theorems.hex_96.hex_12.Thm_ssc_cover_parameter_capacity
import Theorems.hex_55.hex_2a.Thm_ssc_ham_choose_bound
import Theorems.hex_b6.hex_de.Thm_ssc_cover_total_cost

open Ssc Ssc.CoverParameters Ssc.CoverGrowth Ssc.CoverLocalCost

attribute [local irreducible] CoverCharge.peak CoverNative.chosenInput CoverOptimum.parts CoverStream.family
set_option maxHeartbeats 1800000

theorem solution :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c p n₀ : ℕ), 0 < c ∧ 2 ≤ n₀ ∧
      ∀ (n m k : ℕ) (sets : Fin m → Finset (Fin n)),
        0 < k → Function.Injective sets → (∀ i, (sets i).card ≤ k) →
        ∃ t : ℕ, Ssc.HaltsUsing M (Ssc.encodeCover k sets) (Ssc.coverAnswer sets)
          t (((Ssc.encodeCover k sets).length + 2) ^ p) ∧
          (n₀ ≤ n → Ssc.epsilon k n ≤ 1 / 3 →
            (t : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * Ssc.coverExponent k n)) := by
  obtain ⟨q,M,c,p,_,machine⟩ := ssc_set_cover_machine_budget
  obtain ⟨n0,large,threshold_⟩ := CoverGrowth.threshold
  refine ⟨q,M,11+5*(5*c+2)+160*(p+1),p,n0,by omega,large,?_⟩
  intro n m k sets hk distinct arity
  let R := CoverCharge.peak sets c k
  obtain ⟨t,halt,price⟩ := machine sets arity (CoverCharge.positive sets c k) (CoverCharge.includes sets c k)
  refine ⟨t,halt,?_⟩
  intro hn range
  have n2 := large.trans hn
  have huge := threshold_ n hn
  have b : CoverWindow.Bounds n m k := CoverWindow.bounds n2 hk huge range
  have choose_ (a : ℕ) (ha : n≤a) : ((a.choose n:ℕ):ℝ)≤(3*(a:ℝ)/n)^n := by
    have e := ssc_ham_choose_bound a n (by omega) ha
    exact e.trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg a)) (Nat.cast_nonneg n))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Nat.cast_nonneg a)) (Nat.cast_nonneg n)) n)
  have local_ (C : Finset (Fin m)) (mem : C∈CoverOptimum.parts sets k) (j : ℕ) :
      cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
        (CoverMinimum.cursor n (groups n) j)).s≤5*(mass k n*logFactor k n) := by
    rw [CoverOptimum.parts,limitEq] at mem
    have few := (ssc_set_cover_sparse_stream sets arity (dPos n m k) (ssc_cover_parameter_capacity n m k)).2.1 C mem
    exact csp _ _ n2 hk (fun i=>arity (C.orderEmbOfFin rfl i)) few.le huge range b choose_
  have grid := CoverTimeClaim.charges sets c hk huge range b (fun C h j _=>local_ C h j)
  let N := (encodeCover k sets).length+2
  let d0 := d n m k
  let e := ell n
  let W := CoverGuess.width n (groups n)
  let A : ℝ := 5*(c:ℝ)+2
  have realPrice : (t:ℝ)≤(N:ℝ)^p*(((d0:ℝ)^e)^2*(2:ℝ)^(k*e)+(d0:ℝ)^e*((2:ℝ)^W*(R:ℝ))) := by exact_mod_cast price
  have total := ssc_cover_total_cost n2 hk sets distinct arity e p d0 A (by exact_mod_cast dPos n m k) (by dsimp [A];positivity) range b.ellWidth b.radixBound
  have ab : ((2:ℝ)^W*(R:ℝ))≤factor k n^(A*mass k n) := by simpa only [A,R,W,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using grid
  have up := mul_le_mul_of_nonneg_left ab (show 0≤(d0:ℝ)^e by positivity)
  let firstTerm := ((d0:ℝ)^e)^2*(2:ℝ)^(k*e)
  have fee := mul_le_mul_of_nonneg_left (add_le_add (le_refl firstTerm) up) (show 0≤(N:ℝ)^p by positivity)
  have twoE : (d0:ℝ)^(2*e)=((d0:ℝ)^e)^2 := by rw [Nat.mul_comm 2 e,pow_mul]
  calc
    (t:ℝ) ≤ (N:ℝ)^p*(firstTerm+(d0:ℝ)^e*factor k n^(A*mass k n)) := realPrice.trans fee
    _ = ((2:ℝ)^(k*e)*(d0:ℝ)^(2*e)+(d0:ℝ)^e*factor k n^(A*mass k n))*(N:ℝ)^p := by rw [twoE]; dsimp only [firstTerm];ring
    _ ≤ (2:ℝ)^((11+5*A+160*((p:ℝ)+1))*coverExponent k n) := total
    _ = _ := by simp [A]
