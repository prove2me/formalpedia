-- Prove2me | Definitions.hex_cf.hex_8d.Def_NCTBatch146
-- name    : NCTBatch146
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:34:07.97234+00:00
-- url     : https://prove2.me/theorems/cf8da974-a255-5faf-9099-7b1084663d1d
-- title:
--   The honest strategy for the Pauli questions
-- statement:
--   Explicit Pauli measurements and their coarse grainings satisfy the edge and low-degree checks of the Pauli game. These calculations provide the corresponding part of perfect completeness.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/HonestPauliGame.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.HonestPauliMeasurements, MIPRE.Background.Introspection.HonestPauliCoarse, MIPRE.Background.Introspection.HonestPauliEdges, MIPRE.Background.Introspection.HonestPauliLowDegree.

import Definitions.hex_e2.hex_18.Def_NCTBatch116
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_82.hex_47.Def_NCTBatch100
import Definitions.hex_bc.hex_5f.Def_NCTBatch145

/- MIPRE.Background.Introspection.HonestPauliMeasurements -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The honest measurements for all twenty-six Pauli question types

Every measurement uses the same field register tensor one qubit. The low-degree
questions read functions of a Pauli outcome; the commuting and anticommuting
branches use the actual verifier phase. All answer constructors and inactive
branches are explicit.
-/

noncomputable section

namespace MIPRE.QLD.Honest

open Matrix Finset Weyl LCS Introspection Classical
open scoped Kronecker

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}

abbrev Space (F : Type*) (m : ℕ) := Register F m × Fin 2

def liftOp (M : Matrix (Register F m) (Register F m) ℂ) : Matrix (Space F m) (Space F m) ℂ :=
  M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

omit [Field F] [Algebra (ZMod 2) F] in
theorem liftOp_isPVM {A : Type*} [Fintype A] [DecidableEq A]
    {P : A → Matrix (Register F m) (Register F m) ℂ} (hP : IsPVM P) :
    IsPVM (fun a => liftOp (P a)) where
  isSelfAdjoint a := by simp only [liftOp, conjTranspose_kronecker, hP.isSelfAdjoint, conjTranspose_one]
  idem a := by rw [liftOp, ← mul_kronecker_mul, hP.idem, one_mul]
  sum_eq_one := by
    simp only [liftOp]
    rw [← sum_kronecker_left, hP.sum_eq_one, one_kronecker_one]

def pauliLift (W : Bas) (h : Register F m) : Matrix (Space F m) (Space F m) ℂ :=
  liftOp (pauliOp W h)

theorem pauliLift_isPVM (W : Bas) : IsPVM (pauliLift (F := F) (m := m) W) :=
  liftOp_isPVM (pauliOp_isPVM W)

def probeLift (ω : Omega F m) (W : Bas) (b : ZMod 2) : Matrix (Space F m) (Space F m) ℂ :=
  liftOp (probeOp ω W b)

theorem probeLift_isPVM (ω : Omega F m) (W : Bas) : IsPVM (probeLift ω W) :=
  liftOp_isPVM (probeOp_isPVM ω W)

theorem probeOp_eq_projector (ω : Omega F m) (W : Bas) (b : ZMod 2) :
    probeOp ω W b = observableToProjector (basis W (probeVector ω W)) b := by
  rw [← probe_observable]
  have h := binary_measurement_eq_projector _ (probeOp_isMeasurementSystem ω W) b
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simpa [observableToProjector, observableSign] using h

theorem probeOp_commute (ω : Omega F m) (h : gam ω = 0) (a b : ZMod 2) :
    Commute (probeOp ω .X a) (probeOp ω .Z b) := by
  rw [probeOp_eq_projector, probeOp_eq_projector]
  exact commute_observableToProjector (probe_basis_commute ω h) a b

theorem probeLift_commute (ω : Omega F m) (h : gam ω = 0) (a b : ZMod 2) :
    Commute (probeLift ω .X a) (probeLift ω .Z b) := by
  change liftOp _ * liftOp _ = liftOp _ * liftOp _
  simp only [liftOp, ← mul_kronecker_mul]
  rw [(probeOp_commute ω h a b).eq]

/-- The polynomial coefficient answer to a line query. -/
def lineAnswer (n : ℕ) (u v : LIDT.Point F m) (h : Register F m) : LIDT.LinePoly F n :=
  fun i => (LowDegree.lineRestrict u v (LowDegree.ldEnc h)).coeff i.val

def pairLabel (p : ZMod 2 × ZMod 2) : Bas → ZMod 2
  | .X => p.1
  | .Z => p.2

def pairBranch (ω : Omega F m) : (Bas → ZMod 2) → Matrix (Space F m) (Space F m) ℂ :=
  if gam ω = 0 then
    fibSum (fun p : ZMod 2 × ZMod 2 => probeLift ω .X p.1 * probeLift ω .Z p.2) pairLabel
  else readout (fun _ : Space F m => (0 : Bas → ZMod 2))

theorem pairBranch_isPVM (ω : Omega F m) : IsPVM (pairBranch ω) := by
  unfold pairBranch
  split_ifs with h
  · exact isPVM_fibSum (joint_measurement_isPVM _ _ (probeLift_isPVM ω .X)
      (probeLift_isPVM ω .Z) (probeLift_commute ω h)) _
  · exact readout_isPVM _

def pairBBranch (ω : Omega F m) (W : Bas) : ZMod 2 → Matrix (Space F m) (Space F m) ℂ :=
  if gam ω = 0 then probeLift ω W else readout (fun _ : Space F m => (0 : ZMod 2))

theorem pairBBranch_isPVM (ω : Omega F m) (W : Bas) : IsPVM (pairBBranch ω W) := by
  unfold pairBBranch
  split_ifs
  · exact probeLift_isPVM ω W
  · exact readout_isPVM _

def constraintBranch (ω : Omega F m) (c : Fin LCS.MagicSquare.layout.r) :
    (Fin 3 → ZMod 2) → Matrix (Space F m) (Space F m) ℂ :=
  if gam ω = 0 then readout (fun _ : Space F m => (0 : Fin 3 → ZMod 2))
  else HonestMagicSquare.constraintOp (basis .X (probeVector ω .X)) (basis .Z (probeVector ω .Z)) c

theorem constraintBranch_isPVM (ω : Omega F m) (c : Fin LCS.MagicSquare.layout.r) :
    IsPVM (constraintBranch ω c) := by
  unfold constraintBranch
  split_ifs with h
  · exact readout_isPVM _
  · exact HonestMagicSquare.constraintOp_isPVM (probe_basis_isObservable ω .X)
      (probe_basis_isObservable ω .Z) (probe_basis_anticommute ω h) c

def variableBranch (ω : Omega F m) (j : Fin LCS.MagicSquare.layout.s) :
    ZMod 2 → Matrix (Space F m) (Space F m) ℂ :=
  if gam ω = 0 then readout (fun _ : Space F m => (0 : ZMod 2))
  else HonestMagicSquare.variableOp (basis .X (probeVector ω .X)) (basis .Z (probeVector ω .Z)) j

theorem variableBranch_isPVM (ω : Omega F m) (j : Fin LCS.MagicSquare.layout.s) :
    IsPVM (variableBranch ω j) := by
  unfold variableBranch
  split_ifs with h
  · exact readout_isPVM _
  · exact HonestMagicSquare.variableOp_isPVM (probe_basis_isObservable ω .X)
      (probe_basis_isObservable ω .Z) (probe_basis_anticommute ω h) j

/-- All twenty-six measurements on the actual question and answer alphabets. -/
def answerOp [NeZero m] (hm : m ∣ Fintype.card F) :
    Question F m → Answer F m d → Matrix (Space F m) (Space F m) ℂ
  | .point W u => fibSum (pauliLift W) (fun h => .val (MvPolynomial.eval u (LowDegree.ldEnc h)))
  | .aline W u s => fibSum (pauliLift W)
      (fun h => .apoly (lineAnswer d u (Pi.single (LIDT.CL.chi hm s) 1) h))
  | .dline W u _ v => fibSum (pauliLift W) (fun h => .dpoly (lineAnswer (m * d) u v h))
  | .pauli W => fibSum (pauliLift W) Answer.pauliAns
  | .pairB W ω => fibSum (pairBBranch ω W) Answer.bit
  | .pair ω => fibSum (pairBranch ω) Answer.bitPair
  | .con c ω => fibSum (constraintBranch ω c) Answer.bitTriple
  | .var j ω => fibSum (variableBranch ω j) Answer.bit

theorem answerOp_isPVM [NeZero m] (hm : m ∣ Fintype.card F) (q : Question F m) :
    IsPVM (answerOp (d := d) hm q) := by
  cases q with
  | point W u => exact isPVM_fibSum (pauliLift_isPVM W) _
  | aline W u s => exact isPVM_fibSum (pauliLift_isPVM W) _
  | dline W u s v => exact isPVM_fibSum (pauliLift_isPVM W) _
  | pauli W => exact isPVM_fibSum (pauliLift_isPVM W) _
  | pairB W ω => exact isPVM_fibSum (pairBBranch_isPVM ω W) _
  | pair ω => exact isPVM_fibSum (pairBranch_isPVM ω) _
  | con c ω => exact isPVM_fibSum (constraintBranch_isPVM ω c) _
  | var j ω => exact isPVM_fibSum (variableBranch_isPVM ω j) _

omit [Field F] [Fintype F] [Algebra (ZMod 2) F] in
theorem fibre_format_zero {X : Type*} [Fintype X]
    (P : X → Matrix (Space F m) (Space F m) ℂ) (f : X → Answer F m d)
    (q : Question F m) (hf : ∀ x, q.fmtOk (f x) = true) (a : Answer F m d)
    (ha : q.fmtOk a = false) : fibSum P f a = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : f x = a := (Finset.mem_filter.mp hx).2
  have hh := hf x
  rw [hx', ha] at hh
  contradiction

/-- Every malformed answer has zero effect, for every question. -/
theorem answerOp_format_zero [NeZero m] (hm : m ∣ Fintype.card F) (q : Question F m)
    (a : Answer F m d) (ha : q.fmtOk a = false) : answerOp hm q a = 0 := by
  cases q <;> apply fibre_format_zero <;> try exact ha
  all_goals intro x; rfl

theorem answerOp_pauli [NeZero m] (hm : m ∣ Fintype.card F) (W : Bas) (h : Register F m) :
    answerOp (d := d) hm (.pauli W) (.pauliAns h) = pauliLift W h := by
  simp [answerOp, fibSum, Finset.sum_filter]

theorem variableBranch_X (ω : Omega F m) (h : gam ω ≠ 0) (b : ZMod 2) :
    variableBranch ω (LCS.MagicSquare.v 0) b = probeLift ω .X b := by
  rw [variableBranch, if_neg h]
  change HonestMagicSquare.variableOp _ _ 0 b = _
  rw [HonestMagicSquare.variableOp_zero, probeLift, liftOp,
    probeOp_eq_projector]

theorem variableBranch_Z (ω : Omega F m) (h : gam ω ≠ 0) (b : ZMod 2) :
    variableBranch ω (LCS.MagicSquare.v 4) b = probeLift ω .Z b := by
  rw [variableBranch, if_neg h]
  change HonestMagicSquare.variableOp _ _ 4 b = _
  rw [HonestMagicSquare.variableOp_four, probeLift, liftOp,
    probeOp_eq_projector]

end MIPRE.QLD.Honest

end
end

/- MIPRE.Background.Introspection.HonestPauliCoarse -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact coarse-measurement algebra for honest Pauli edges -/

noncomputable section

namespace MIPRE.QLD.Honest

open Matrix Finset Introspection Classical
open scoped Kronecker

section General
variable {I X Y A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B]

omit [DecidableEq I] in
theorem fibre_commute (M : X → Matrix I I ℂ) (N : Y → Matrix I I ℂ)
    (f : X → A) (g : Y → B) (hc : ∀ x y, Commute (M x) (N y)) (a : A) (b : B) :
    Commute (fibSum M f a) (fibSum N g b) := by
  unfold fibSum
  exact Commute.sum_left _ _ _ (fun x _ => Commute.sum_right _ _ _ (fun y _ => hc x y))

omit [DecidableEq I] in
theorem fibre_reject (M : X → Matrix I I ℂ) (N : Y → Matrix I I ℂ)
    (f : X → A) (g : Y → B) (D : A → B → Bool)
    (hz : ∀ x y, D (f x) (g y) = false → M x * N y = 0)
    (a : A) (b : B) (hr : D a b = false) : fibSum M f a * fibSum N g b = 0 := by
  unfold fibSum
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro y hy
  exact hz x y (by simpa only [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] using hr)

theorem pvm_fibre_commute (P : X → Matrix I I ℂ) (hP : IsPVM P)
    (f : X → A) (g : X → B) (a : A) (b : B) :
    Commute (fibSum P f a) (fibSum P g b) := by
  apply fibre_commute
  intro x y
  by_cases h : x = y
  · subst y; exact Commute.refl _
  · change P x * P y = P y * P x
    rw [hP.orthogonal h, hP.orthogonal (Ne.symm h)]

theorem pvm_fibre_reject (P : X → Matrix I I ℂ) (hP : IsPVM P)
    (f : X → A) (g : X → B) (D : A → B → Bool)
    (hgood : ∀ x, D (f x) (g x) = true) (a : A) (b : B) (hr : D a b = false) :
    fibSum P f a * fibSum P g b = 0 := by
  apply fibre_reject P P f g D _ a b hr
  intro x y hxy
  by_cases h : x = y
  · subst y; rw [hgood] at hxy; contradiction
  · exact hP.orthogonal h

omit [Fintype I] in
theorem readout_constant (x₀ x : A) :
    readout (fun _ : I => x₀) x = if x₀ = x then (1 : Matrix I I ℂ) else 0 := by
  by_cases h : x₀ = x <;> simp [readout, h]

theorem readout_constant_commute (x₀ x : A) (M : Matrix I I ℂ) :
    Commute (readout (fun _ : I => x₀) x) M := by
  rw [readout_constant]
  split_ifs
  · exact Commute.one_left _
  · exact Commute.zero_left _

omit [Fintype I] [DecidableEq I] in
theorem fibre_comp [Fintype A] (P : X → Matrix I I ℂ) (f : X → A) (g : A → B) (b : B) :
    fibSum (fibSum P f) g b = fibSum P (fun x => g (f x)) b := by
  have hm : ∀ x ∈ univ.filter (fun x => g (f x) = b),
      f x ∈ univ.filter (fun a => g a = b) :=
    fun x hx => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hf : ∀ a ∈ univ.filter (fun a => g a = b),
      (univ.filter (fun x => g (f x) = b)).filter (fun x => f x = a) =
        univ.filter (fun x => f x = a) := by
    intro a ha
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro x _
    constructor
    · exact And.right
    · intro hx
      exact ⟨by rw [hx]; exact (Finset.mem_filter.mp ha).2, hx⟩
  unfold fibSum
  rw [← Finset.sum_fiberwise_of_maps_to hm P]
  exact Finset.sum_congr rfl fun a ha => by rw [hf a ha]
end General

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem liftOp_fibSum {X A : Type*} [Fintype X] [DecidableEq A]
    (P : X → Matrix (Register F m) (Register F m) ℂ) (f : X → A) (a : A) :
    liftOp (fibSum P f a) = fibSum (fun x => liftOp (P x)) f a := by
  simp only [liftOp, fibSum, sum_kronecker_left]

theorem probeLift_eq_fibSum (ω : Omega F m) (W : Bas) :
    probeLift ω W = fibSum (pauliLift W) (probeLabel ω W) := by
  funext b
  exact liftOp_fibSum _ _ b

end MIPRE.QLD.Honest

end
end

/- MIPRE.Background.Introspection.HonestPauliEdges -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The commuting and Magic Square edges of the honest Pauli strategy -/

noncomputable section

namespace MIPRE.QLD.Honest

open Matrix Finset Weyl LCS Introspection Classical
open scoped Kronecker

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {m d : ℕ} [NeZero m]

theorem pvm_commute {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {P : X → Matrix I I ℂ} (hP : IsPVM P) (x y : X) : Commute (P x) (P y) := by
  by_cases h : x = y
  · subst y; exact Commute.refl _
  · change P x * P y = P y * P x
    rw [hP.orthogonal h, hP.orthogonal (Ne.symm h)]

theorem answerOp_point_pairB_commute (hm : m ∣ Fintype.card F)
    (ω : Omega F m) (W : Bas) (a b : Answer F m d) :
    Commute (answerOp hm (.point W (ω.pt W)) a) (answerOp hm (.pairB W ω) b) := by
  by_cases h : gam ω = 0
  · simp only [answerOp, pairBBranch, if_pos h, probeLift_eq_fibSum, fibre_comp]
    exact pvm_fibre_commute _ (pauliLift_isPVM W) _ _ a b
  · simp only [answerOp, pairBBranch, if_neg h]
    apply fibre_commute
    intro x y
    exact (readout_constant_commute 0 y _).symm

theorem answerOp_point_pairB_reject (hm : m ∣ Fintype.card F)
    (ω : Omega F m) (W : Bas) (a b : Answer F m d)
    (hr : accepts hm (.point W (ω.pt W)) (.pairB W ω) a b = false) :
    answerOp hm (.point W (ω.pt W)) a * answerOp hm (.pairB W ω) b = 0 := by
  by_cases h : gam ω = 0
  · simp only [answerOp, pairBBranch, if_pos h, probeLift_eq_fibSum, fibre_comp]
    apply pvm_fibre_reject _ (pauliLift_isPVM W) _ _
      (accepts hm (.point W (ω.pt W)) (.pairB W ω)) _ a b hr
    intro x
    simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h, probeLabel]
  · simp only [answerOp, pairBBranch, if_neg h]
    apply fibre_reject _ _ _ _ (accepts hm (.point W (ω.pt W)) (.pairB W ω)) _ a b hr
    intro x y hxy
    simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h] at hxy

/-- The cells used to anchor the two Pauli probes. -/
def distinguished : Bas → Fin LCS.MagicSquare.layout.s
  | .X => LCS.MagicSquare.v 0
  | .Z => LCS.MagicSquare.v 4

omit [NeZero m] in
theorem variableBranch_distinguished (ω : Omega F m) (h : gam ω ≠ 0) (W : Bas) :
    variableBranch ω (distinguished W) = probeLift ω W := by
  funext b
  cases W
  · exact variableBranch_X ω h b
  · exact variableBranch_Z ω h b

theorem answerOp_point_var_commute (hm : m ∣ Fintype.card F)
    (ω : Omega F m) (W : Bas) (a b : Answer F m d) :
    Commute (answerOp hm (.point W (ω.pt W)) a)
      (answerOp hm (.var (distinguished W) ω) b) := by
  by_cases h : gam ω = 0
  · simp only [answerOp, variableBranch, if_pos h]
    apply fibre_commute
    intro x y
    exact (readout_constant_commute 0 y _).symm
  · simp only [answerOp, variableBranch_distinguished ω h, probeLift_eq_fibSum, fibre_comp]
    exact pvm_fibre_commute _ (pauliLift_isPVM W) _ _ a b

theorem answerOp_point_var_reject (hm : m ∣ Fintype.card F)
    (ω : Omega F m) (W : Bas) (a b : Answer F m d)
    (hr : accepts hm (.point W (ω.pt W)) (.var (distinguished W) ω) a b = false) :
    answerOp hm (.point W (ω.pt W)) a * answerOp hm (.var (distinguished W) ω) b = 0 := by
  by_cases h : gam ω = 0
  · simp only [answerOp, variableBranch, if_pos h]
    apply fibre_reject _ _ _ _ (accepts hm (.point W (ω.pt W)) (.var (distinguished W) ω)) _ a b hr
    intro x y hxy
    simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h] at hxy
  · simp only [answerOp, variableBranch_distinguished ω h, probeLift_eq_fibSum, fibre_comp]
    apply pvm_fibre_reject _ (pauliLift_isPVM W) _ _
      (accepts hm (.point W (ω.pt W)) (.var (distinguished W) ω)) _ a b hr
    intro x
    cases W <;> simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest,
      h, probeLabel, distinguished, Omega.r]

theorem answerOp_con_var_commute (hm : m ∣ Fintype.card F) (ω : Omega F m)
    (c : Fin LCS.MagicSquare.layout.r) (j : Fin LCS.MagicSquare.layout.s)
    (hj : j ∈ LCS.MagicSquare.layout.V c) (a b : Answer F m d) :
    Commute (answerOp hm (.con c ω) a) (answerOp hm (.var j ω) b) := by
  simp only [answerOp]
  apply fibre_commute
  intro x y
  by_cases h : gam ω = 0
  · simp only [constraintBranch, variableBranch, if_pos h]
    exact readout_constant_commute 0 x _
  · simp only [constraintBranch, variableBranch, if_neg h]
    have hh := (HonestMagicSquare.variable_constraint_commute
      (probe_basis_anticommute ω h) c (LCS.MagicSquare.cellIdx c j) x y).symm
    simpa only [HonestMagicSquare.cellIndex, LCS.MagicSquare.cell_cellIdx hj] using hh

theorem answerOp_con_var_reject (hm : m ∣ Fintype.card F) (ω : Omega F m)
    (c : Fin LCS.MagicSquare.layout.r) (j : Fin LCS.MagicSquare.layout.s)
    (hj : j ∈ LCS.MagicSquare.layout.V c) (a b : Answer F m d)
    (hr : accepts hm (.con c ω) (.var j ω) a b = false) :
    answerOp hm (.con c ω) a * answerOp hm (.var j ω) b = 0 := by
  simp only [answerOp]
  apply fibre_reject _ _ _ _ (accepts hm (.con c ω) (.var j ω)) _ a b hr
  intro x y hxy
  by_cases h : gam ω = 0
  · simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h] at hxy
  · simp only [constraintBranch, variableBranch, if_neg h]
    have hb : ¬ (x 0 + x 1 + x 2 = LCS.MagicSquare.game.b c ∧ x (LCS.MagicSquare.cellIdx c j) = y) := by
      intro hh
      have ht : accepts (d := d) hm (.con c ω) (.var j ω) (.bitTriple x) (.bit y) = true := by
        simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h, hj,
          Fin.sum_univ_three, hh.1, hh.2]
      rw [ht] at hxy
      contradiction
    have hh := HonestMagicSquare.constraint_reject_zero (probe_basis_isObservable ω .X)
      (probe_basis_isObservable ω .Z) (probe_basis_anticommute ω h)
      c x (LCS.MagicSquare.cellIdx c j) y hb
    simpa only [HonestMagicSquare.cellIndex, LCS.MagicSquare.cell_cellIdx hj] using hh

omit [NeZero m] in
theorem probe_joint_commute (ω : Omega F m) (h : gam ω = 0)
    (W : Bas) (b : ZMod 2) (p : ZMod 2 × ZMod 2) :
    Commute (probeLift ω W b) (probeLift ω .X p.1 * probeLift ω .Z p.2) := by
  cases W
  · exact (pvm_commute (probeLift_isPVM ω .X) b p.1).mul_right (probeLift_commute ω h b p.2)
  · exact (probeLift_commute ω h p.1 b).symm.mul_right (pvm_commute (probeLift_isPVM ω .Z) b p.2)

omit [NeZero m] in
theorem probe_joint_reject (ω : Omega F m) (h : gam ω = 0)
    (W : Bas) (b : ZMod 2) (p : ZMod 2 × ZMod 2) (hb : b ≠ pairLabel p W) :
    probeLift ω W b * (probeLift ω .X p.1 * probeLift ω .Z p.2) = 0 := by
  cases W <;> simp only [pairLabel] at hb
  · rw [← mul_assoc, (probeLift_isPVM ω .X).orthogonal hb, zero_mul]
  · rw [← mul_assoc, (probeLift_commute ω h p.1 b).eq.symm, mul_assoc,
      (probeLift_isPVM ω .Z).orthogonal hb, mul_zero]

theorem answerOp_pairB_pair_commute (hm : m ∣ Fintype.card F)
    (ω : Omega F m) (W : Bas) (a b : Answer F m d) :
    Commute (answerOp hm (.pairB W ω) a) (answerOp hm (.pair ω) b) := by
  by_cases h : gam ω = 0
  · simp only [answerOp, pairBBranch, pairBranch, if_pos h, fibre_comp]
    exact fibre_commute _ _ _ _ (probe_joint_commute ω h W) a b
  · simp only [answerOp, pairBBranch, pairBranch, if_neg h]
    apply fibre_commute
    intro x y
    exact readout_constant_commute 0 x _

theorem answerOp_pairB_pair_reject (hm : m ∣ Fintype.card F)
    (ω : Omega F m) (W : Bas) (a b : Answer F m d)
    (hr : accepts hm (.pairB W ω) (.pair ω) a b = false) :
    answerOp hm (.pairB W ω) a * answerOp hm (.pair ω) b = 0 := by
  by_cases h : gam ω = 0
  · simp only [answerOp, pairBBranch, pairBranch, if_pos h, fibre_comp]
    apply fibre_reject _ _ _ _ (accepts hm (.pairB W ω) (.pair ω)) _ a b hr
    intro x y hxy
    apply probe_joint_reject ω h W x y
    intro he
    simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h, he] at hxy
  · simp only [answerOp, pairBBranch, pairBranch, if_neg h]
    apply fibre_reject _ _ _ _ (accepts hm (.pairB W ω) (.pair ω)) _ a b hr
    intro x y hxy
    simp [accepts, subtests, Question.ty, Question.fmtOk, pairTest, h] at hxy

end MIPRE.QLD.Honest

end
end

/- MIPRE.Background.Introspection.HonestPauliLowDegree -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The honest Pauli strategy passes its actual low-degree edges

The coefficient vectors used by the measurements are restrictions of the
same multilinear encoding. Both seeded line types include their sampled
point, including zero diagonal directions. Coarse measurements of the same
Pauli PVM therefore commute and have zero product on every rejected pair.
-/

noncomputable section
namespace MIPRE.QLD.Honest
open Matrix Finset Weyl LCS Introspection Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem eval_lineAnswer {n : ℕ} (u v : LIDT.Point F m) (h : Register F m)
    (hn : (LowDegree.lineRestrict u v (LowDegree.ldEnc h)).natDegree ≤ n) (t : F) :
    (lineAnswer n u v h).eval t = MvPolynomial.eval (u + t • v) (LowDegree.ldEnc h) := by
  rw [← LowDegree.eval_lineRestrict]
  unfold LIDT.LinePoly.eval lineAnswer
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (LowDegree.lineRestrict u v (LowDegree.ldEnc h)).coeff i * t ^ i) (n + 1)]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn) t).symm

omit [Algebra (ZMod 2) F] in
/-- The seeded representative and parameter recover even a degenerate line. -/
theorem lowDeg_lineAnswer_rep {n : ℕ} (v u : LIDT.Point F m) (h : Register F m)
    (hn : (LowDegree.lineRestrict (LIDT.CL.rep v u) v (LowDegree.ldEnc h)).natDegree ≤ n) :
    lowDeg (LIDT.CL.rep v u) v u (lineAnswer n (LIDT.CL.rep v u) v h)
      (MvPolynomial.eval u (LowDegree.ldEnc h)) = true := by
  unfold lowDeg LIDT.CL.lineVsPoint
  apply decide_eq_true
  refine ⟨⟨LIDT.CL.lineParam (LIDT.CL.rep v u) v u,
    (LIDT.CL.rep_add_lineParam_smul v u).symm⟩, ?_⟩
  intro j
  rw [eval_lineAnswer _ _ _ hn, LIDT.CL.rep_add_lineParam_smul]

omit [Algebra (ZMod 2) F] in
theorem lowDeg_axis_lineAnswer (hd : 1 ≤ d) (i : Fin m) (u : LIDT.Point F m)
    (h : Register F m) :
    lowDeg (LIDT.CL.rep (Pi.single i 1) u) (Pi.single i 1) u
      (lineAnswer d (LIDT.CL.rep (Pi.single i 1) u) (Pi.single i 1) h)
      (MvPolynomial.eval u (LowDegree.ldEnc h)) = true := by
  exact lowDeg_lineAnswer_rep _ _ h
    ((LowDegree.natDegree_lineRestrict_single_le _ _ _).trans
      ((LowDegree.degreeOf_ldEnc_le h i).trans hd))

omit [Algebra (ZMod 2) F] in
theorem lowDeg_diagonal_lineAnswer (hd : 1 ≤ d) (v u : LIDT.Point F m)
    (h : Register F m) :
    lowDeg (LIDT.CL.rep v u) v u (lineAnswer (m * d) (LIDT.CL.rep v u) v h)
      (MvPolynomial.eval u (LowDegree.ldEnc h)) = true := by
  apply lowDeg_lineAnswer_rep
  exact (LowDegree.natDegree_lineRestrict_le _ _ _).trans
    ((LowDegree.totalDegree_ldEnc_le h).trans (by simpa using Nat.mul_le_mul_left m hd))

variable [NeZero m]

theorem answerOp_aline_point_commute (hm : m ∣ Fintype.card F) (c : Content F m)
    (W : Bas) (a b : Answer F m d) :
    Commute (answerOp hm (c.question hm (.aline W)) a)
      (answerOp hm (c.question hm (.point W)) b) :=
  pvm_fibre_commute (pauliLift W) (pauliLift_isPVM W) _ _ a b

theorem answerOp_dline_point_commute (hm : m ∣ Fintype.card F) (c : Content F m)
    (W : Bas) (a b : Answer F m d) :
    Commute (answerOp hm (c.question hm (.dline W)) a)
      (answerOp hm (c.question hm (.point W)) b) :=
  pvm_fibre_commute (pauliLift W) (pauliLift_isPVM W) _ _ a b

theorem answerOp_pauli_point_commute (hm : m ∣ Fintype.card F) (c : Content F m)
    (W : Bas) (a b : Answer F m d) :
    Commute (answerOp hm (c.question hm (.pauli W)) a)
      (answerOp hm (c.question hm (.point W)) b) :=
  pvm_fibre_commute (pauliLift W) (pauliLift_isPVM W) _ _ a b

theorem answerOp_aline_point_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (c : Content F m) (W : Bas) (a b : Answer F m d)
    (hr : accepts hm (c.question hm (.aline W)) (c.question hm (.point W)) a b = false) :
    answerOp hm (c.question hm (.aline W)) a *
      answerOp hm (c.question hm (.point W)) b = 0 := by
  apply pvm_fibre_reject (pauliLift W) (pauliLift_isPVM W) _ _
    (accepts hm (c.question hm (.aline W)) (c.question hm (.point W))) _ a b hr
  intro h
  simpa [accepts, Content.question, Question.fmtOk, subtests, Question.ty, pairTest] using
    lowDeg_axis_lineAnswer hd (LIDT.CL.chi hm c.s) (c.pt W) h

theorem answerOp_dline_point_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (c : Content F m) (W : Bas) (a b : Answer F m d)
    (hr : accepts hm (c.question hm (.dline W)) (c.question hm (.point W)) a b = false) :
    answerOp hm (c.question hm (.dline W)) a *
      answerOp hm (c.question hm (.point W)) b = 0 := by
  apply pvm_fibre_reject (pauliLift W) (pauliLift_isPVM W) _ _
    (accepts hm (c.question hm (.dline W)) (c.question hm (.point W))) _ a b hr
  intro h
  simpa [accepts, Content.question, Question.fmtOk, subtests, Question.ty, pairTest] using
    lowDeg_diagonal_lineAnswer hd (LIDT.CL.zeroBelow (LIDT.CL.chi hm c.s) c.v) (c.pt W) h

theorem answerOp_pauli_point_reject (hm : m ∣ Fintype.card F)
    (c : Content F m) (W : Bas) (a b : Answer F m d)
    (hr : accepts hm (c.question hm (.pauli W)) (c.question hm (.point W)) a b = false) :
    answerOp hm (c.question hm (.pauli W)) a *
      answerOp hm (c.question hm (.point W)) b = 0 := by
  apply pvm_fibre_reject (pauliLift W) (pauliLift_isPVM W) _ _
    (accepts hm (c.question hm (.pauli W)) (c.question hm (.point W))) _ a b hr
  intro h
  simp [accepts, Content.question, Question.fmtOk, subtests, Question.ty, pairTest]

end MIPRE.QLD.Honest

end
end

/- MIPRE.Background.Introspection.HonestPauliGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Perfect PCC play of the full Pauli basis game

All question types use the actual honest field-register measurements and a
single extra qubit. The sampler's support supplies one common content for
both questions; every graph edge is handled, including its reverse and every
self-loop. Wrong-format answers retain zero effects throughout.
-/

noncomputable section
namespace MIPRE.QLD.Honest
open Matrix Finset Weyl LCS Introspection Classical
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {m d : ℕ} [NeZero m]

-- Keep this finite predicate calculation independent of QLD's analytical
-- swap module, whose imports include the orthonormalization development.
set_option maxHeartbeats 1000000 in
theorem pairTest_reverse (hm : m ∣ Fintype.card F)
    (x y : Question F m) (a b : Answer F m d) :
    pairTest hm x y a b = pairTest hm y x b a := by
  cases x <;> cases y <;> cases a <;> cases b <;> simp [pairTest]

theorem accepts_reverse (hm : m ∣ Fintype.card F)
    (x y : Question F m) (a b : Answer F m d) :
    accepts hm x y a b = accepts hm y x b a := by
  have hs : subtests hm x y a b = subtests hm y x b a := by
    rw [subtests, subtests]
    by_cases h : x.ty = y.ty
    · rw [if_pos h, if_pos h.symm]
      by_cases hab : a = b
      · rw [hab]
      · rw [decide_eq_false hab, decide_eq_false (Ne.symm hab)]
    · rw [if_neg h, if_neg (fun hc => h hc.symm), pairTest_reverse]
  rw [accepts, accepts, hs]
  cases hx : x.fmtOk a <;> cases hy : y.fmtOk b <;> simp

/-- Every positive-probability question pair comes from one actual content
and an adjacent ordered pair of types. -/
theorem qldGame_positive_content (hm : m ∣ Fintype.card F)
    (x y : Question F m) (h : 0 < (qldGame (d := d) hm).μ x y) :
    ∃ (c : Content F m) (t u : Ty), adj t u = true ∧
      x = c.question hm t ∧ y = c.question hm u := by
  have hex : ∃ sm : Sample F m,
      (sm.2.question hm sm.1.val.1, sm.2.question hm sm.1.val.2) = (x, y) := by
    by_contra hn
    push Not at hn
    have hz : (qldGame (d := d) hm).μ x y = 0 := by
      change (∑ sm : Sample F m, (Fintype.card (Sample F m) : ℝ)⁻¹ *
        if (sm.2.question hm sm.1.val.1, sm.2.question hm sm.1.val.2) = (x, y)
          then 1 else 0) = 0
      simp only [if_neg (hn _), mul_zero, sum_const_zero]
    rw [hz] at h
    exact (lt_irrefl 0 h).elim
  obtain ⟨⟨e, c⟩, he⟩ := hex
  exact ⟨c, e.val.1, e.val.2, e.prop,
    (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- Same-question effects commute, including zero effects of malformed answers. -/
theorem answerOp_self_commute (hm : m ∣ Fintype.card F)
    (q : Question F m) (a b : Answer F m d) :
    Commute (answerOp hm q a) (answerOp hm q b) := by
  by_cases hab : a = b
  · subst b; exact Commute.refl _
  · change answerOp hm q a * answerOp hm q b = answerOp hm q b * answerOp hm q a
    rw [(answerOp_isPVM hm q).orthogonal hab,
      (answerOp_isPVM hm q).orthogonal (Ne.symm hab)]

/-- The actual self-loop rejects only products that vanish. -/
theorem answerOp_self_reject (hm : m ∣ Fintype.card F)
    (q : Question F m) (a b : Answer F m d)
    (hr : accepts hm q q a b = false) : answerOp hm q a * answerOp hm q b = 0 := by
  by_cases hab : a = b
  · subst b
    have hf : q.fmtOk a = false := by simpa [accepts, subtests] using hr
    rw [answerOp_format_zero hm q a hf, zero_mul]
  · exact (answerOp_isPVM hm q).orthogonal hab

theorem adjRaw_cases (t u : Ty) (h : adjRaw t u = true) :
    (∃ W, t = .aline W ∧ u = .point W) ∨
    (∃ W, t = .dline W ∧ u = .point W) ∨
    (∃ W, t = .point W ∧ u = .pauli W) ∨
    (∃ W, t = .point W ∧ u = .pairB W) ∨
    (∃ W, t = .pairB W ∧ u = .pair) ∨
    (∃ W, t = .point W ∧ u = .var (distinguished W)) ∨
    (∃ i j, t = .con i ∧ u = .var j ∧ j ∈ MagicSquare.layout.V i) := by
  revert t u
  decide

/-- Commutation on every forward non-loop type-graph edge. -/
theorem answerOp_adjRaw_commute (hm : m ∣ Fintype.card F)
    (c : Content F m) (t u : Ty) (h : adjRaw t u = true) (a b : Answer F m d) :
    Commute (answerOp hm (c.question hm t) a) (answerOp hm (c.question hm u) b) := by
  rcases adjRaw_cases t u h with ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ |
    ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, hj⟩
  · exact answerOp_aline_point_commute hm c W a b
  · exact answerOp_dline_point_commute hm c W a b
  · exact (answerOp_pauli_point_commute hm c W b a).symm
  · exact answerOp_point_pairB_commute hm c.omega W a b
  · exact answerOp_pairB_pair_commute hm c.omega W a b
  · exact answerOp_point_var_commute hm c.omega W a b
  · exact answerOp_con_var_commute hm c.omega i j hj a b

/-- Rejected effects vanish on every forward non-loop edge. -/
theorem answerOp_adjRaw_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (c : Content F m) (t u : Ty) (h : adjRaw t u = true) (a b : Answer F m d)
    (hr : accepts hm (c.question hm t) (c.question hm u) a b = false) :
    answerOp hm (c.question hm t) a * answerOp hm (c.question hm u) b = 0 := by
  rcases adjRaw_cases t u h with ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ |
    ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, hj⟩
  · exact answerOp_aline_point_reject hm hd c W a b hr
  · exact answerOp_dline_point_reject hm hd c W a b hr
  · rw [(answerOp_pauli_point_commute hm c W b a).eq.symm]
    exact answerOp_pauli_point_reject hm c W b a
      ((accepts_reverse hm _ _ b a).trans hr)
  · exact answerOp_point_pairB_reject hm c.omega W a b hr
  · exact answerOp_pairB_pair_reject hm c.omega W a b hr
  · exact answerOp_point_var_reject hm c.omega W a b hr
  · exact answerOp_con_var_reject hm c.omega i j hj a b hr

/-- Every sampled edge, including reverse edges and self-loops, commutes. -/
theorem answerOp_sampled_commute (hm : m ∣ Fintype.card F)
    (c : Content F m) (t u : Ty) (h : adj t u = true) (a b : Answer F m d) :
    Commute (answerOp hm (c.question hm t) a) (answerOp hm (c.question hm u) b) := by
  have he : t = u ∨ adjRaw t u = true ∨ adjRaw u t = true := by
    simpa only [adj, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h
  rcases he with rfl | hf | hb
  · exact answerOp_self_commute hm _ a b
  · exact answerOp_adjRaw_commute hm c t u hf a b
  · exact (answerOp_adjRaw_commute hm c u t hb b a).symm

/-- Every rejected outcome pair on the sampler's support has zero product. -/
theorem answerOp_sampled_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (c : Content F m) (t u : Ty) (h : adj t u = true) (a b : Answer F m d)
    (hr : accepts hm (c.question hm t) (c.question hm u) a b = false) :
    answerOp hm (c.question hm t) a * answerOp hm (c.question hm u) b = 0 := by
  have he : t = u ∨ adjRaw t u = true ∨ adjRaw u t = true := by
    simpa only [adj, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h
  rcases he with rfl | hf | hb
  · exact answerOp_self_reject hm _ a b hr
  · exact answerOp_adjRaw_reject hm hd c t u hf a b hr
  · rw [(answerOp_adjRaw_commute hm c u t hb b a).eq.symm]
    exact answerOp_adjRaw_reject hm hd c u t hb b a
      ((accepts_reverse hm _ _ b a).trans hr)

/-- Commutation on the actual question distribution, without replacing it
by a type-only support condition. -/
theorem answerOp_commute (hm : m ∣ Fintype.card F)
    (x y : Question F m) (h : 0 < (qldGame (d := d) hm).μ x y) (a b : Answer F m d) :
    Commute (answerOp hm x a) (answerOp hm y b) := by
  obtain ⟨c, t, u, hadj, rfl, rfl⟩ := qldGame_positive_content hm x y h
  exact answerOp_sampled_commute hm c t u hadj a b

/-- The actual Pauli-game predicate vanishes on every rejected honest product. -/
theorem answerOp_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (x y : Question F m) (h : 0 < (qldGame (d := d) hm).μ x y) (a b : Answer F m d)
    (hr : (qldGame hm).D x y a b = false) : answerOp hm x a * answerOp hm y b = 0 := by
  obtain ⟨c, t, u, hadj, rfl, rfl⟩ := qldGame_positive_content hm x y h
  exact answerOp_sampled_reject hm hd c t u hadj a b hr

/-- One honest finite-dimensional strategy for all twenty-six question types. -/
def strategy (hm : m ∣ Fintype.card F) : SyncStrategy (qldGame (d := d) hm).doubled where
  d := Fintype.card (Space F m)
  d_pos := Fintype.card_pos
  P :=
    { M := fun q a => registerOp (Fintype.equivFin (Space F m)).symm (answerOp hm q.2 a)
      selfAdjoint := fun q a => by
        rw [Matrix.star_eq_conjTranspose]
        exact (registerOp_isPVM _ (answerOp_isPVM hm q.2)).isSelfAdjoint a
      projective := fun q a => (registerOp_isPVM _ (answerOp_isPVM hm q.2)).idem a
      normalized := fun q => (registerOp_isPVM _ (answerOp_isPVM hm q.2)).sum_eq_one }

theorem doubled_positive (hm : m ∣ Fintype.card F)
    (p q : Bool × Question F m) (h : 0 < (qldGame (d := d) hm).doubled.μ p q) :
    (p.1 = false ∧ q.1 = true) ∧ 0 < (qldGame (d := d) hm).μ p.2 q.2 := by
  have ht : p.1 = false ∧ q.1 = true := by
    by_contra hn
    simp only [MIPRE.Game.doubled_μ, if_neg hn] at h
    exact (lt_irrefl 0 h).elim
  exact ⟨ht, by simpa only [MIPRE.Game.doubled_μ, if_pos ht] using h⟩

set_option backward.isDefEq.respectTransparency false in
theorem strategy_isPCC (hm : m ∣ Fintype.card F) : (strategy (d := d) hm).IsPCC := by
  intro p q h a b
  have hc := (answerOp_commute hm p.2 q.2 (doubled_positive hm p q h).2 a b).eq
  have hh := congrArg (registerOp (Fintype.equivFin (Space F m)).symm) hc
  simpa only [strategy, registerOp_mul] using hh

set_option backward.isDefEq.respectTransparency false in
theorem strategy_value (hm : m ∣ Fintype.card F) (hd : 1 ≤ d) :
    (strategy (d := d) hm).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro p q h a b hr
  obtain ⟨ht, hm'⟩ := doubled_positive hm p q h
  have hd' : (qldGame hm).D p.2 q.2 a b = false := by
    change (if p.1 = false ∧ q.1 = true then (qldGame hm).D p.2 q.2 a b else false) = false at hr
    simpa only [if_pos ht] using hr
  have hh := congrArg (registerOp (Fintype.equivFin (Space F m)).symm)
    (answerOp_reject hm hd p.2 q.2 hm' a b hd')
  rw [show registerOp (Fintype.equivFin (Space F m)).symm
    (0 : Matrix (Space F m) (Space F m) ℂ) = 0 from rfl] at hh
  have hz : (strategy (d := d) hm).P.M p a * (strategy hm).P.M q b = 0 := by
    simpa only [strategy, registerOp_mul] using hh
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- The actual Pauli basis game has a perfect PCC strategy, using its field
register and one additional qubit. -/
theorem exists_perfectPCC (hm : m ∣ Fintype.card F) (hd : 1 ≤ d) :
    ∃ S : SyncStrategy (qldGame (d := d) hm).doubled,
      S.IsPCC ∧ S.value = 1 ∧ S.d = 2 * Fintype.card (Register F m) := by
  refine ⟨strategy hm, strategy_isPCC hm, strategy_value hm hd, ?_⟩
  simp [strategy, Space, Fintype.card_prod, Nat.mul_comm]

end MIPRE.QLD.Honest
end

end


