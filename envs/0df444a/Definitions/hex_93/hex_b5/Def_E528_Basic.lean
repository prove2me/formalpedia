-- Prove2me | Definitions.hex_93.hex_b5.Def_E528_Basic
-- name    : E528_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:26.28942+00:00
-- url     : https://prove2.me/theorems/93b5ce1d-92ae-5b18-874d-953c02e719e4
-- title:
--   Definitions from Basic: IsBridge, IsSAW, left, right, Step, rev, vec, b, bridges, connectiveConstant, f, f_submul, instDecidablePredForallFinStepIsBridge, instDecidablePredForallFinStepIsSAW, isSAW_of
-- statement:
--   Definitions used in the formal proof of Erdos Problem 528: `IsBridge`, `IsSAW`, `left`, `right`, `Step`, `rev`, `vec`, `b`, `bridges`, `connectiveConstant`, `f`, `f_submul`, `instDecidablePredForallFinStepIsBridge`, `instDecidablePredForallFinStepIsSAW`, `isSAW_of_forall_true`, `left`, `left_right_inj`, `one_le_f`, `pos`, `pos_add`, `pos_left`, `pow_le_f`, `right`, `saws`, `stepVec`, `stepVec_left`, `stepVec_right`, `sum_coords_pos_of_forall_true`, `sum_coords_vec_true`, `u`, `u_subadditive`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean

import Mathlib

open Finset Filter Topology

namespace Erdos528

/-- A unit step in `ℤᵏ`: a coordinate and a sign (`true` = `+1`). -/
abbrev Step (k : ℕ) := Fin k × Bool

variable {k : ℕ}

/-- The vector `± eᵢ` of a step. -/
def Step.vec (s : Step k) : Fin k → ℤ := Pi.single s.1 (if s.2 then 1 else -1)

/-- The opposite step. -/
def Step.rev (s : Step k) : Step k := (s.1, !s.2)

/-- The `i`-th step vector of a walk, and `0` past its end. -/
def stepVec {n : ℕ} (w : Fin n → Step k) (i : ℕ) : Fin k → ℤ :=
  if h : i < n then (w ⟨i, h⟩).vec else 0

/-- The position of a walk after `j` steps. -/
def pos {n : ℕ} (w : Fin n → Step k) (j : ℕ) : Fin k → ℤ :=
  ∑ i ∈ range j, stepVec w i

/-- A walk is self-avoiding if it never visits the same point twice. -/
def IsSAW {n : ℕ} (w : Fin n → Step k) : Prop :=
  ∀ a, a ≤ n → ∀ b, b ≤ n → pos w a = pos w b → a = b

instance {n : ℕ} : DecidablePred (@IsSAW k n) := fun w => by
  unfold IsSAW; infer_instance

/-- The self-avoiding walks of `n` steps in `ℤᵏ`. -/
def saws (k n : ℕ) : Finset (Fin n → Step k) := univ.filter IsSAW

/-- `f(n, k)`: the number of self-avoiding walks of `n` steps in `ℤᵏ` from the origin. -/
def f (n k : ℕ) : ℕ := (saws k n).card

section Cut

variable {m n : ℕ}

/-- The first `m` steps of a walk of `m + n` steps. -/
def left (w : Fin (m + n) → Step k) : Fin m → Step k := fun i => w (Fin.castAdd n i)

/-- The last `n` steps of a walk of `m + n` steps. -/
def right (w : Fin (m + n) → Step k) : Fin n → Step k := fun i => w (Fin.natAdd m i)

lemma stepVec_left (w : Fin (m + n) → Step k) {i : ℕ} (hi : i < m) :
    stepVec (left w) i = stepVec w i := by
  simp [stepVec, left, hi, show i < m + n by omega]

lemma stepVec_right (w : Fin (m + n) → Step k) (i : ℕ) :
    stepVec (right w) i = stepVec w (m + i) := by
  by_cases hi : i < n
  · simp [stepVec, right, hi, show m + i < m + n by omega]
  · simp [stepVec, hi, show ¬ m + i < m + n by omega]

lemma pos_left (w : Fin (m + n) → Step k) {j : ℕ} (hj : j ≤ m) :
    pos (left w) j = pos w j := by
  unfold pos
  refine sum_congr rfl fun i hi => stepVec_left w ?_
  simp at hi; omega

lemma pos_add (w : Fin (m + n) → Step k) (j : ℕ) :
    pos w (m + j) = pos w m + pos (right w) j := by
  unfold pos
  rw [sum_range_add]
  simp [stepVec_right]

lemma left_right_inj {w w' : Fin (m + n) → Step k} (hl : left w = left w')
    (hr : right w = right w') : w = w' := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrFun hl i
  · exact congrFun hr i

lemma IsSAW.left {w : Fin (m + n) → Step k} (hw : IsSAW w) : IsSAW (left w) := by
  intro a ha b hb hab
  rw [pos_left w ha, pos_left w hb] at hab
  exact hw a (by omega) b (by omega) hab

lemma IsSAW.right {w : Fin (m + n) → Step k} (hw : IsSAW w) : IsSAW (right w) := by
  intro a ha b hb hab
  have := hw (m + a) (by omega) (m + b) (by omega) (by rw [pos_add, pos_add, hab])
  omega

end Cut

/-- **Submultiplicativity.** Cutting a self-avoiding walk of `m + n` steps after `m` steps gives
two self-avoiding walks, and the pair determines the walk. -/
theorem f_submul (m n k : ℕ) : f (m + n) k ≤ f m k * f n k := by
  unfold f
  rw [← card_product]
  refine card_le_card_of_injOn (fun w => (left w, right w)) ?_ ?_
  · intro w hw
    simp only [saws, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp [saws, hw.left, hw.right]
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    exact left_right_inj h.1 h.2

lemma sum_coords_vec_true (i : Fin k) : ∑ x, (Step.vec (i, true)) x = 1 := by
  simp [Step.vec]

lemma sum_coords_pos_of_forall_true {n : ℕ} (w : Fin n → Step k) (hw : ∀ i, (w i).2 = true)
    {j : ℕ} (hj : j ≤ n) : ∑ x, pos w j x = j := by
  induction j with
  | zero => simp [pos]
  | succ j ih =>
    have hjn : j < n := by omega
    rw [pos, sum_range_succ, ← pos]
    simp only [Pi.add_apply, sum_add_distrib, ih (by omega), stepVec, hjn, dif_pos]
    have : w ⟨j, hjn⟩ = ((w ⟨j, hjn⟩).1, true) := Prod.ext rfl (hw _)
    rw [this, sum_coords_vec_true]
    push_cast; ring

lemma isSAW_of_forall_true {n : ℕ} (w : Fin n → Step k) (hw : ∀ i, (w i).2 = true) :
    IsSAW w := by
  intro a ha b hb hab
  have := congrArg (fun v => ∑ x, v x) hab
  simp only [sum_coords_pos_of_forall_true w hw ha, sum_coords_pos_of_forall_true w hw hb] at this
  exact_mod_cast this

/-- Walks that only step in positive directions are self-avoiding, so `kⁿ ≤ f(n, k)`. -/
theorem pow_le_f (n k : ℕ) : k ^ n ≤ f n k := by
  have : (univ : Finset (Fin n → Fin k)).card = k ^ n := by simp
  rw [← this, f]
  refine card_le_card_of_injOn (fun c i => (c i, true)) ?_ ?_
  · intro c _
    simp only [saws, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact isSAW_of_forall_true _ fun _ => rfl
  · intro c _ c' _ h
    funext i
    exact congrArg Prod.fst (congrFun h i)

lemma one_le_f (n : ℕ) (hk : 1 ≤ k) : 1 ≤ f n k :=
  le_trans (one_le_pow₀ hk) (pow_le_f n k)

/-- `log f(n, k)`, a subadditive sequence. -/
noncomputable def u (k : ℕ) (n : ℕ) : ℝ := Real.log (f n k)

lemma u_subadditive (hk : 1 ≤ k) : Subadditive (u k) := by
  intro m n
  have hm : (0 : ℝ) < f m k := by exact_mod_cast one_le_f m hk
  have hn : (0 : ℝ) < f n k := by exact_mod_cast one_le_f n hk
  unfold u
  rw [← Real.log_mul hm.ne' hn.ne']
  apply Real.log_le_log (by exact_mod_cast one_le_f (m + n) hk)
  exact_mod_cast f_submul m n k

/-- The connective constant `C_k = lim f(n, k)^{1/n}`. -/
noncomputable def connectiveConstant (k : ℕ) : ℝ :=
  limUnder atTop fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))

section Bridges

/-- A *bridge* in direction `i`: a self-avoiding walk whose `i`-th coordinate after `j ≥ 1` steps
is strictly above its start and at most its end. -/
def IsBridge (i : Fin k) {n : ℕ} (w : Fin n → Step k) : Prop :=
  IsSAW w ∧ ∀ j, 1 ≤ j → j ≤ n → 0 < pos w j i ∧ pos w j i ≤ pos w n i

instance (i : Fin k) {n : ℕ} : DecidablePred (@IsBridge k i n) := fun w => by
  unfold IsBridge; infer_instance

/-- The bridges of `n` steps in direction `i`. -/
def bridges (i : Fin k) (n : ℕ) : Finset (Fin n → Step k) := univ.filter (IsBridge i)

/-- `b(n)`: the number of bridges of `n` steps in direction `i`. -/
def b (i : Fin k) (n : ℕ) : ℕ := (bridges i n).card

end Bridges

end Erdos528


