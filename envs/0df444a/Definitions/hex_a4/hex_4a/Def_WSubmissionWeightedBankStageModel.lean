-- Prove2me | Definitions.hex_a4.hex_4a.Def_WSubmissionWeightedBankStageModel
-- name    : WSubmissionWeightedBankStageModel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:16:03.747375+00:00
-- url     : https://prove2.me/theorems/a44a5728-73a5-568d-8055-c81eed2b0bad
-- title:
--   W module Submission.Weighted.BankStageModel
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0b.hex_c7.Def_WSubmissionWeightedCache
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_c9.hex_e2.Def_WSubmissionThreeSumTernaryTransform
import Definitions.hex_5b.hex_8b.Def_WSubmissionThreeSumLightTernaryMetadata
import Definitions.hex_4f.hex_54.Def_WSubmissionThreeSumLightTernaryPass
import Definitions.hex_0c.hex_4e.Def_WSubmissionThreeSumLightTernaryInversePass
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Exact compact bank indices and stage values for the actual assembly loops. -/
namespace ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000

structure Enumeration (N T n : ℕ) where
  word : ℕ→TritWord N
  mem : ∀ j<n, WeightedCache.cost ![0,1705524319087108937388754,3413539902549447179746664] (word j)≤T
  complete : ∀ R : TritWord N, WeightedCache.cost ![0,1705524319087108937388754,3413539902549447179746664] R≤T → ∃ j<n, word j=R

def lowerWord {N : ℕ} (R : TritWord N) (i : Fin N) (e : Fin 3) : TritWord N :=
  Function.update R i (min e (R i))

theorem lowerWord_below {N : ℕ} (R : TritWord N) (i : Fin N) (e : Fin 3) :
    Below (lowerWord R i e) R := update_below R i _ (min_le_right _ _)

theorem lowerWord_of_le {N : ℕ} (R : TritWord N) (i : Fin N) (e : Fin 3) (he : e≤R i) :
    lowerWord R i e=Function.update R i e := by simp [lowerWord,min_eq_left he]

theorem lowerWord_zero {N : ℕ} (R : TritWord N) (i : Fin N) :
    lowerWord R i 0=Function.update R i 0 := by
  apply lowerWord_of_le
  exact Fin.zero_le _

theorem min_one (q : Fin 3) : min (1 : Fin 3) q=clampOne q := by
  fin_cases q <;> decide

theorem lowerWord_one {N : ℕ} (R : TritWord N) (i : Fin N) :
    lowerWord R i 1=Function.update R i (clampOne (R i)) := by simp [lowerWord,min_one]

theorem lowerWord_two {N : ℕ} (R : TritWord N) (i : Fin N) : lowerWord R i 2=R := by
  have hm : min (2 : Fin 3) (R i)=R i := by generalize R i=q; fin_cases q <;> decide
  simp [lowerWord,hm]

noncomputable def index {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (e : Fin 3) (j : ℕ) : ℕ :=
  if hj : j<n then Classical.choose (E.complete (lowerWord (E.word j) i e)
    ((WeightedCache.cost_mono WeightedCache.concrete_cost_mono (lowerWord_below (E.word j) i e)).trans (E.mem j hj))) else 0

theorem index_spec {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (e : Fin 3) (j : ℕ) (hj : j<n) :
    index E i e j<n ∧ E.word (index E i e j)=lowerWord (E.word j) i e := by
  unfold index
  rw [dif_pos hj]
  exact Classical.choose_spec (E.complete _ ((WeightedCache.cost_mono WeightedCache.concrete_cost_mono (lowerWord_below (E.word j) i e)).trans (E.mem j hj)))

theorem index_update {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (e : Fin 3) (j : ℕ) (hj : j<n) (he : e≤E.word j i) :
    E.word (index E i e j)=Function.update (E.word j) i e :=
  (index_spec E i e j hj).2.trans (lowerWord_of_le _ _ _ he)

theorem index_zero_code {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (j : ℕ) (hj : j<n) :
    address (E.word (index E i 0 j))=
      LightTernaryCodes.zeroCode (2*N) (low i) (high i) (address (E.word j)) := by
  rw [(index_spec E i 0 j hj).2,lowerWord_zero,zeroCode_eq_update]

theorem index_one_code {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (j : ℕ) (hj : j<n) :
    address (E.word (index E i 1 j))=
      LightTernaryCodes.oneCode (2*N) (high i) (address (E.word j)) := by
  rw [(index_spec E i 1 j hj).2,lowerWord_one,oneCode_eq_update]

theorem index_two_code {N T n : ℕ} (E : Enumeration N T n) (i : Fin N)
    (j : ℕ) (hj : j<n) : address (E.word (index E i 2 j))=address (E.word j) := by
  rw [(index_spec E i 2 j hj).2,lowerWord_two]

def forwardStage {N : ℕ} (K : ℕ) (F : TritWord N→ℤ) : TritWord N→ℤ :=
  runZeta (coords N K) F

@[simp] theorem forwardStage_zero {N : ℕ} (F : TritWord N→ℤ) : forwardStage 0 F=F := by
  simp [forwardStage,runZeta]

theorem forwardStage_succ {N K : ℕ} (hK : K<N) (F : TritWord N→ℤ) :
    forwardStage (K+1) F=coordinateZeta ⟨K,hK⟩ (forwardStage K F) := by
  rw [forwardStage,coords_succ hK]
  rfl

theorem zetaDigit_abs (f : Fin 3→ℤ) (B : ℤ) (hf : ∀ d, |f d|≤B) (q : Fin 3) :
    |zetaDigit f q|≤4*B := by
  have hB : 0≤B := (abs_nonneg (f 0)).trans (hf 0)
  unfold zetaDigit
  split_ifs
  · exact (hf 0).trans (by omega)
  · exact (abs_add_le _ _).trans (by linarith [hf 0,hf 1])
  · have hm : |2*f 1|≤2*B := by rw [abs_mul]; norm_num; linarith [hf 1]
    calc
      |f 0+2*f 1+f 2|≤|f 0+2*f 1|+|f 2| := abs_add_le _ _
      _≤(|f 0|+|2*f 1|)+|f 2| := add_le_add (abs_add_le _ _) le_rfl
      _≤4*B := by linarith [hf 0,hf 2]

theorem forwardStage_abs {N : ℕ} (K : ℕ) (hK : K≤N) (F : TritWord N→ℤ) (V : ℕ)
    (hF : ∀ R, |F R|≤(V : ℤ)) (R : TritWord N) :
    |forwardStage K F R|≤((4^K : ℕ) : ℤ)*(V : ℤ) := by
  induction K generalizing R with
  | zero => simpa using hF R
  | succ K ih =>
    have hKN : K<N := by omega
    rw [forwardStage_succ hKN]
    have hh := zetaDigit_abs (fun d => forwardStage K F (Function.update R ⟨K,hKN⟩ d))
      (((4^K : ℕ) : ℤ)*(V : ℤ)) (fun d => ih (by omega) _) (R ⟨K,hKN⟩)
    simpa [coordinateZeta,pow_succ,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hh

theorem forwardStage_full {N : ℕ} (F : TritWord N→ℤ) :
    forwardStage N F=ThreeSum.TernaryEuler.binomialZeta F := by
  have ht : (List.finRange N).take N=List.finRange N := List.take_of_length_le (by simp)
  exact ThreeSum.TernaryTransform.runZeta_eq_binomialZeta (coords N N) (coords_nodup N N)
    (by simp [coords,ht]) F

end ThreeSum.WeightedBankStageModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


