-- Prove2me | Definitions.hex_b4.hex_8d.Def_WSubmissionWeightedFrozenTime
-- name    : WSubmissionWeightedFrozenTime
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:37:00.03628+00:00
-- url     : https://prove2.me/theorems/b48d2530-80a0-5115-b7aa-a5b90f127c13
-- title:
--   W module Submission.Weighted.FrozenTime
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_46.hex_6f.Def_WSubmissionWeightedFrozenPrepare
import Definitions.hex_52.hex_25.Def_WSubmissionWeightedFrozenQueryCost
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

namespace ThreeSum.LightWeightedFrozenQuery
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryFrozenQueryStages
open ThreeSum.WeightedFrozenQueryCost
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

def queryTime {N : ℕ} (L T K : ℕ) (R : TritWord N) : ℕ :=
  10000*(N+L+1)*work T (coords N K) R

@[simp] theorem queryTime_zero {N : ℕ} (L T : ℕ) (R : TritWord N) :
    queryTime L T 0 R=10000*(N+L+1) := by simp [queryTime,work]

theorem work_bank {N : ℕ} (T : ℕ) (is : List (Fin N)) (R : TritWord N)
    (h : cacheCost R≤T) : work T is R=1 := by cases is <;> simp [work,h]

theorem queryTime_bank {N : ℕ} (L T K : ℕ) (R : TritWord N) (h : cacheCost R≤T) :
    queryTime L T K R=10000*(N+L+1) := by simp [queryTime,work_bank T _ R h]

theorem queryTime_lookup {N : ℕ} (L T K : ℕ) (R : TritWord N) :
    LightTernaryQueryLookup.time L+100≤queryTime L T K R := by
  have hw : 1≤work T (coords N K) R := by
    cases h : coords N K with
    | nil => simp [work]
    | cons i rest => simp only [work]; split_ifs <;> omega
  have hl := LightTernaryQueryLookup.time_bound L
  unfold queryTime
  nlinarith

theorem queryTime_step {N K : ℕ} (L T : ℕ) (R : TritWord N) (hK : K<N)
    (hbank : T<cacheCost R) :
    let i : Fin N :=⟨K,hK⟩
    let t := fun d : Fin 3 => if d≤R i then queryTime L T K (Function.update R i d) else 0
    prepTime N+(t 0+t 1+t 2+200)≤queryTime L T (K+1) R := by
  dsimp only
  have hsum :
      (if (0 : Fin 3)≤R ⟨K,hK⟩ then queryTime L T K (Function.update R ⟨K,hK⟩ 0) else 0)+
      (if (1 : Fin 3)≤R ⟨K,hK⟩ then queryTime L T K (Function.update R ⟨K,hK⟩ 1) else 0)+
      (if (2 : Fin 3)≤R ⟨K,hK⟩ then queryTime L T K (Function.update R ⟨K,hK⟩ 2) else 0) =
      10000*(N+L+1)*(∑ d : Fin 3, if d≤R ⟨K,hK⟩ then
        work T (coords N K) (Function.update R ⟨K,hK⟩ d) else 0) := by
    simp [queryTime,Fin.sum_univ_succ,mul_ite,Nat.mul_add,Nat.add_assoc]
  rw [hsum,queryTime,coords_succ hK,work,if_neg (by omega : ¬cacheCost R≤T)]
  unfold prepTime LightTernaryCodes.digitTime LightTernaryCodes.zeroTime LightMaskErase.time
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem queryTime_near_card {N : ℕ} (L T K : ℕ) (hK : K≤N) (R : TritWord N) :
    queryTime L T K R≤10000*(N+L+1)*(K+1)*
      (WeightedNearBankEnumeration.nearWords (capWord (coords N K) R) (cacheCost R+3413539902549447179746663-T)).card := by
  have hw := work_le_capWord_card T (coords N K) (coords_nodup N K) R
  have h := Nat.mul_le_mul_left (10000*(N+L+1)) hw
  simpa [queryTime,coords_length hK,Nat.mul_assoc] using h

theorem digitCount_wordList {N : ℕ} (R : TritWord N) (d : Fin 3) :
    digitCount R d=((WeightedBankEnumeration.wordList R).map
      (fun a : ℕ => if a=d.val then 1 else 0)).sum := by
  simp [WeightedBankEnumeration.wordList,List.map_ofFn,List.sum_ofFn,digitCount,Fin.ext_iff]

theorem full_capWord_list {N : ℕ} (R : TritWord N) :
    WeightedBankEnumeration.wordList (capWord (coords N N) R)=
      (WeightedBankEnumeration.wordList R).reverse := by
  have ht : (List.finRange N).take N=List.finRange N := List.take_of_length_le (by simp)
  rw [wordList_capWord]
  simp [WeightedFrozenQueryCost.caps,coords,ht,WeightedBankEnumeration.wordList,List.ofFn_eq_map]

theorem full_capWord_digitCount {N : ℕ} (R : TritWord N) (d : Fin 3) :
    digitCount (capWord (coords N N) R) d=digitCount R d := by
  rw [digitCount_wordList,full_capWord_list]
  simp [List.map_reverse,←digitCount_wordList]

theorem queryTime_gibbs {N : ℕ} (L T : ℕ) (R : TritWord N)
    (z : ℝ) (hz : 0≤z) (hz1 : z≤1) :
    (queryTime L T N R : ℝ)*z^(cacheCost R+3413539902549447179746663-T)≤
      10000*(N+L+1)*(N+1)*(1+z^1705524319087108937388754)^digitCount R 1*(1+z^1708015583462338242357910+z^3413539902549447179746664)^digitCount R 2 := by
  have hg := work_gibbs_counts T (coords N N) (coords_nodup N N) R z hz hz1
  have hm := mul_le_mul_of_nonneg_left hg
    (by positivity : (0 : ℝ)≤10000*(N+L+1))
  simpa [queryTime,Nat.cast_mul,Nat.cast_add,coords_length (le_refl N),
    full_capWord_digitCount,mul_assoc] using hm

end ThreeSum.LightWeightedFrozenQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


