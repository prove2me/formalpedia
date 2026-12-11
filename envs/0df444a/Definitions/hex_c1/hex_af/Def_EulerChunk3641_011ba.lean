-- Prove2me | Definitions.hex_c1.hex_af.Def_EulerChunk3641_011ba
-- name    : EulerChunk3641_011ba
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:35:55.864944+00:00
-- url     : https://prove2.me/theorems/c1afec28-d8d4-5afe-a15d-88d40b3da7b3
-- title:
--   Euler chunk 011ba
-- statement:
--   Euler chunk 011ba, the next block in the Euler comparator theory, following the established staged handoff under handoffs/euler. Formalization note: staged handoff, sandbox lake build OK wall 21.5s (imports narrowed 54->19, predecessor only); the chunk imports its declared predecessor Def_EulerChunk3641_011bz.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/011ba/chunk_011ba.lean (gate run122).

import Definitions.hex_8f.hex_ac.Def_EulerChunk3641_011bz
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-! Genuine within-interval time derivatives commute with the finite packet algebra. -/

noncomputable section

namespace EulerPacketCylinderField.TimeDerivative

open Set Finset EulerPacketProfileRecursion EulerVolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T}
  {raw raw' next next' : VectorField}
  {G : Field P T raw} {G' : Field P T raw'}
  {H : Field P T next} {H' : Field P T next'}

theorem zero : TimeDerivative hT (Field.zero P T) (Field.zero P T) := by
  intro t
  exact hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (0 : EulerLiftedGradientSpace.LiftL2 P)

theorem add (hG : TimeDerivative hT G G') (hH : TimeDerivative hT H H') :
    TimeDerivative hT (G.add H) (G'.add H') := by
  intro t
  exact (hG t).add (hH t)

theorem smul (hG : TimeDerivative hT G G') (c : ℝ) :
    TimeDerivative hT (G.smul c) (G'.smul c) := by
  intro t
  exact (hG t).const_smul c

theorem finsetSum {ι : Type*} (s : Finset ι) (f f' : ι → VectorField)
    (G : ∀ i, Field P T (f i)) (G' : ∀ i, Field P T (f' i))
    (hG : ∀ i ∈ s, TimeDerivative hT (G i) (G' i)) :
    TimeDerivative hT (Field.finsetSum s f G) (Field.finsetSum s f' G') := by
  intro t
  have h := HasDerivWithinAt.fun_sum (u := s) (fun i hi => hG i hi t)
  change HasDerivWithinAt (fun r => (∑ i ∈ s, (G i).path) (projIcc 0 T hT r))
    ((∑ i ∈ s, (G' i).path) t) (Icc (0 : ℝ) T) t
  simp only [ContinuousMap.sum_apply]
  exact h

theorem of_path_eq (hG : TimeDerivative hT G G')
    (h : H.path=G.path) (h' : H'.path=G'.path) : TimeDerivative hT H H' := by
  unfold TimeDerivative
  rw [h,h']
  exact hG

end EulerPacketCylinderField.TimeDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Reindexing the literal primary/corrector packet into its actual power coefficients. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def shiftUp (M : ℕ) (u : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => truncate M u n

def assemble (M : ℕ) (u c : ℕ → V) (n : ℕ) : V :=
  truncate M u n + shiftUp M c n

theorem evaluate_shiftUp (M : ℕ) (κ : ℝ) (u : ℕ → V) :
    evaluate (M+1) κ (shiftUp M u) = κ • evaluate M κ u := by
  unfold evaluate
  rw [sum_range_succ']
  simp only [shiftUp, smul_zero, add_zero, smul_sum, smul_smul]
  apply sum_congr rfl
  intro i hi
  rw [truncate_of_le M i u (by have h := mem_range.mp hi; omega), pow_succ']

theorem evaluate_assemble (M : ℕ) (κ : ℝ) (u c : ℕ → V) :
    evaluate (M+1) κ (assemble M u c) = evaluate M κ u + κ • evaluate M κ c := by
  change evaluate (M+1) κ (fun n => truncate M u n+shiftUp M c n) = _
  rw [evaluate_add, evaluate_shiftUp, evaluate_truncate_extend M (M+1) (by omega)]

theorem evaluate_from_one (M : ℕ) (κ : ℝ) (u : ℕ → V) (hu : u 0=0) :
    evaluate M κ u = ∑ i ∈ range M, κ^(i+1) • u (i+1) := by
  unfold evaluate
  rw [sum_range_succ']
  simp only [hu, smul_zero, add_zero]

/-- Equation (13), with the extra final corrector retained rather than dropped. -/
theorem evaluate_assemble_from_one (M : ℕ) (κ : ℝ) (u c : ℕ → V)
    (hu : u 0=0) (hc : c 0=0) :
    evaluate (M+1) κ (assemble M u c) =
      ∑ i ∈ range M, (κ^(i+1) • u (i+1) + κ^(i+2) • c (i+1)) := by
  rw [evaluate_assemble, evaluate_from_one M κ u hu, evaluate_from_one M κ c hc,
    smul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul, show i+2=(i+1)+1 by omega, pow_succ']

omit [Module ℝ V] in
theorem assemble_zero (M : ℕ) (u c : ℕ → V) (hu : u 0=0) :
    assemble M u c 0 = 0 := by
  simp [assemble, shiftUp, hu]

omit [Module ℝ V] in
theorem assemble_interior (M n : ℕ) (hn : 1 ≤ n) (hMn : n ≤ M) (u c : ℕ → V) :
    assemble M u c n = u n+c (n-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, assemble, shiftUp, truncate_of_le M (j+1) u hMn,
    truncate_of_le M j c (by omega), Nat.add_sub_cancel]

omit [Module ℝ V] in
theorem assemble_last (M : ℕ) (u c : ℕ → V) :
    assemble M u c (M+1) = c M := by
  simp only [assemble, shiftUp, truncate_of_gt M (M+1) u (by omega),
    truncate_of_le M M c le_rfl, zero_add]

omit [Module ℝ V] in
theorem assemble_above (M n : ℕ) (hn : M+1 < n) (u c : ℕ → V) :
    assemble M u c n = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [assemble, shiftUp, truncate_of_gt M (j+1) u (by omega),
    truncate_of_gt M j c (by omega), add_zero]

end EulerFiniteGrades
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal packet sums and their genuine first derivatives match the graded assembly. -/

noncomputable section

namespace EulerPacketPointJets

open EulerFiniteGrades Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jet_zero (z : Domain) : jet (fun _ : Domain => (0 : E)) z = 0 := by
  simp [jet]

theorem jet_add (f g : Domain → E) (z : Domain)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    jet (f+g) z = jet f z+jet g z := by
  simp only [jet, Pi.add_apply, fderiv_add hf hg, Prod.mk_add_mk]

theorem jet_truncate (N n : ℕ) (u : ℕ → Domain → E) (z : Domain) :
    jet (truncate N u n) z = truncate N (fun i => jet (u i) z) n := by
  by_cases hn : n ≤ N
  · simp only [truncate_of_le N n _ hn]
  · simp only [truncate_of_gt N n _ (by omega), Pi.zero_def]
    exact jet_zero z

theorem jet_shiftUp (N n : ℕ) (u : ℕ → Domain → E) (z : Domain) :
    jet (shiftUp N u n) z = shiftUp N (fun i => jet (u i) z) n := by
  cases n with
  | zero => exact jet_zero z
  | succ n => exact jet_truncate N n u z

theorem differentiableAt_truncate (N n : ℕ) (u : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (u i) z) :
    DifferentiableAt ℝ (truncate N u n) z := by
  by_cases hn : n ≤ N
  · simpa only [truncate_of_le N n _ hn] using hu n hn
  · simpa only [truncate_of_gt N n _ (by omega), Pi.zero_def] using
      (differentiableAt_const (c := (0 : E)))

theorem differentiableAt_shiftUp (N n : ℕ) (u : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (u i) z) :
    DifferentiableAt ℝ (shiftUp N u n) z := by
  cases n with
  | zero => exact differentiableAt_const (c := (0 : E))
  | succ n => exact differentiableAt_truncate N n u z hu

theorem jet_assemble (N n : ℕ) (u c : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (u i) z)
    (hc : ∀ i ≤ N, DifferentiableAt ℝ (c i) z) :
    jet (assemble N u c n) z =
      assemble N (fun i => jet (u i) z) (fun i => jet (c i) z) n := by
  change jet (truncate N u n+shiftUp N c n) z = _
  rw [jet_add _ _ z (differentiableAt_truncate N n u z hu)
      (differentiableAt_shiftUp N n c z hc), jet_truncate, jet_shiftUp]
  rfl

theorem differentiableAt_assemble (N n : ℕ) (u c : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (u i) z)
    (hc : ∀ i ≤ N, DifferentiableAt ℝ (c i) z) :
    DifferentiableAt ℝ (assemble N u c n) z :=
  (differentiableAt_truncate N n u z hu).add (differentiableAt_shiftUp N n c z hc)

/-- The extra degree N+1 is precisely the final divergence corrector in (13). -/
theorem fieldSum_assemble_from_one (N : ℕ) (κ : ℝ) (u c : ℕ → Domain → E)
    (hu : u 0=0) (hc : c 0=0) (z : Domain) :
    fieldSum (N+1) κ (assemble N u c) z =
      ∑ i ∈ range N, (κ^(i+1) • u (i+1) z+κ^(i+2) • c (i+1) z) := by
  have h := congrArg (fun f : Domain → E => f z)
    (evaluate_assemble_from_one N κ u c hu hc)
  simpa only [fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply, Pi.add_apply] using h

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual path and time-derivative witnesses for finite coefficient assembly. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

variable {P T : ℝ} [Fact (0 < P)]

namespace Field

def truncateFamily (M : ℕ) (f : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (n : ℕ) : Field P T (truncate M f n) := by
  by_cases hn : n ≤ M
  · exact (G n hn).congr (fun _ _ _ => by rw [truncate_of_le M n f hn])
  · exact (Field.zero P T).congr (fun _ _ _ => by rw [truncate_of_gt M n f (by omega)])

def assembleFamily (M : ℕ) (f c : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (H : ∀ i, i ≤ M → Field P T (c i)) :
    (n : ℕ) → Field P T (assemble M f c n)
  | 0 => (truncateFamily M f G 0).congr (fun _ _ _ => by simp only [assemble,shiftUp,add_zero])
  | n+1 => (truncateFamily M f G (n+1)).add (truncateFamily M c H n)

def evaluateFamily (M : ℕ) (κ : ℝ) (f : ℕ → VectorField) (G : ∀ i, Field P T (f i)) :
    Field P T (fieldSum M κ f) :=
  (Field.finsetSum (range (M+1)) (fun i => κ^i • f i) (fun i => (G i).smul (κ^i))).congr
    (fun _ _ _ => by simp only [fieldSum,evaluate,Finset.sum_apply,Pi.smul_apply])

end Field

namespace TimeDerivative

variable {hT : 0 ≤ T}

theorem truncateFamily (M : ℕ) (f f' : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (G' : ∀ i, i ≤ M → Field P T (f' i))
    (hG : ∀ i (hi : i ≤ M), TimeDerivative hT (G i hi) (G' i hi)) (n : ℕ) :
    TimeDerivative hT (Field.truncateFamily M f G n) (Field.truncateFamily M f' G' n) := by
  by_cases hn : n ≤ M
  · simp only [Field.truncateFamily,dif_pos hn]
    exact hG n hn
  · simp only [Field.truncateFamily,dif_neg hn]
    exact zero

theorem assembleFamily (M : ℕ) (f f' c c' : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (G' : ∀ i, i ≤ M → Field P T (f' i))
    (H : ∀ i, i ≤ M → Field P T (c i)) (H' : ∀ i, i ≤ M → Field P T (c' i))
    (hG : ∀ i (hi : i ≤ M), TimeDerivative hT (G i hi) (G' i hi))
    (hH : ∀ i (hi : i ≤ M), TimeDerivative hT (H i hi) (H' i hi)) (n : ℕ) :
    TimeDerivative hT (Field.assembleFamily M f c G H n) (Field.assembleFamily M f' c' G' H' n) := by
  cases n with
  | zero => exact truncateFamily M f f' G G' hG 0
  | succ n => exact (truncateFamily M f f' G G' hG (n+1)).add (truncateFamily M c c' H H' hH n)

theorem evaluateFamily (M : ℕ) (κ : ℝ) (f f' : ℕ → VectorField)
    (G : ∀ i, Field P T (f i)) (G' : ∀ i, Field P T (f' i))
    (hG : ∀ i, TimeDerivative hT (G i) (G' i)) :
    TimeDerivative hT (Field.evaluateFamily M κ f G) (Field.evaluateFamily M κ f' G') :=
  finsetSum (range (M+1)) (fun i => κ^i • f i) (fun i => κ^i • f' i)
    (fun i => (G i).smul (κ^i)) (fun i => (G' i).smul (κ^i)) (fun i _ => (hG i).smul (κ^i))

end TimeDerivative
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Finite packet assembly commutes with the genuine time-within/spatial jets. -/

noncomputable section

namespace EulerPacketPointJets

open EulerFiniteGrades Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SliceDifferentiable (s : Set ℝ) (f : Domain → E) (z : Domain) : Prop :=
  DifferentiableWithinAt ℝ (fun t => f (t,z.2)) s z.1 ∧
    DifferentiableAt ℝ (fun y => f (z.1,y)) z.2

theorem SliceDifferentiable.add {s : Set ℝ} {f g : Domain → E} {z : Domain}
    (hf : SliceDifferentiable s f z) (hg : SliceDifferentiable s g z) :
    SliceDifferentiable s (f+g) z := ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem sliceDifferentiable_zero (s : Set ℝ) (z : Domain) :
    SliceDifferentiable s (0 : Domain → E) z :=
  ⟨differentiableWithinAt_const (c := (0 : E)),differentiableAt_const (c := (0 : E))⟩

theorem joinDerivative_add (v w : E) (A B : SpatialDomain →L[ℝ] E) :
    joinDerivative (v+w) (A+B)=joinDerivative v A+joinDerivative w B := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [joinDerivative_apply, add_apply, smul_add]
  abel

theorem slicedJet_add {s : Set ℝ} {f g : Domain → E} {z : Domain}
    (hf : SliceDifferentiable s f z) (hg : SliceDifferentiable s g z) :
    slicedJet s (f+g) z=slicedJet s f z+slicedJet s g z := by
  simp only [slicedJet, Pi.add_apply, derivWithin_fun_add hf.1 hg.1,
    fderiv_fun_add hf.2 hg.2, joinDerivative_add, Prod.mk_add_mk]

theorem slicedJet_zero' (s : Set ℝ) (z : Domain) : slicedJet s (0 : Domain → E) z=0 := by
  simp [slicedJet, joinDerivative]

theorem sliceDifferentiable_truncate (s : Set ℝ) (N n : ℕ) (u : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, SliceDifferentiable s (u i) z) :
    SliceDifferentiable s (truncate N u n) z := by
  by_cases hn : n ≤ N
  · simpa only [truncate_of_le N n _ hn] using hu n hn
  · simpa only [truncate_of_gt N n _ (by omega)] using sliceDifferentiable_zero (E := E) s z

theorem slicedJet_truncate (s : Set ℝ) (N n : ℕ) (u : ℕ → Domain → E) (z : Domain) :
    slicedJet s (truncate N u n) z=truncate N (fun i => slicedJet s (u i) z) n := by
  by_cases hn : n ≤ N
  · simp only [truncate_of_le N n _ hn]
  · simp only [truncate_of_gt N n _ (by omega), slicedJet_zero']

theorem sliceDifferentiable_shiftUp (s : Set ℝ) (N n : ℕ) (u : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, SliceDifferentiable s (u i) z) :
    SliceDifferentiable s (shiftUp N u n) z := by
  cases n with
  | zero => exact sliceDifferentiable_zero s z
  | succ n => exact sliceDifferentiable_truncate s N n u z hu

theorem slicedJet_shiftUp (s : Set ℝ) (N n : ℕ) (u : ℕ → Domain → E) (z : Domain) :
    slicedJet s (shiftUp N u n) z=shiftUp N (fun i => slicedJet s (u i) z) n := by
  cases n with
  | zero => exact slicedJet_zero' s z
  | succ n => exact slicedJet_truncate s N n u z

theorem slicedJet_assemble (s : Set ℝ) (N n : ℕ) (u c : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, SliceDifferentiable s (u i) z)
    (hc : ∀ i ≤ N, SliceDifferentiable s (c i) z) :
    slicedJet s (assemble N u c n) z=
      assemble N (fun i => slicedJet s (u i) z) (fun i => slicedJet s (c i) z) n := by
  change slicedJet s (truncate N u n+shiftUp N c n) z=_
  rw [slicedJet_add (sliceDifferentiable_truncate s N n u z hu)
    (sliceDifferentiable_shiftUp s N n c z hc), slicedJet_truncate, slicedJet_shiftUp]
  rfl

theorem sliceDifferentiable_assemble (s : Set ℝ) (N n : ℕ) (u c : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, SliceDifferentiable s (u i) z)
    (hc : ∀ i ≤ N, SliceDifferentiable s (c i) z) :
    SliceDifferentiable s (assemble N u c n) z :=
  (sliceDifferentiable_truncate s N n u z hu).add (sliceDifferentiable_shiftUp s N n c z hc)

theorem pressureJet_zero (z : Domain) : pressureJet (0 : Domain → ℝ) z=0 := by
  simp [pressureJet, joinDerivative]

theorem pressureJet_add (f g : Domain → ℝ) (z : Domain)
    (hf : DifferentiableAt ℝ (fun y => f (z.1,y)) z.2)
    (hg : DifferentiableAt ℝ (fun y => g (z.1,y)) z.2) :
    pressureJet (f+g) z=pressureJet f z+pressureJet g z := by
  simp only [pressureJet, Pi.add_apply, fderiv_fun_add hf hg]
  rw [show (0 : ℝ)=0+0 by simp, joinDerivative_add]
  simp only [zero_add, Prod.mk_add_mk]

theorem pressureJet_truncate (N n : ℕ) (u : ℕ → Domain → ℝ) (z : Domain) :
    pressureJet (truncate N u n) z=truncate N (fun i => pressureJet (u i) z) n := by
  by_cases hn : n ≤ N
  · simp only [truncate_of_le N n _ hn]
  · simp only [truncate_of_gt N n _ (by omega), pressureJet_zero]

theorem pressureJet_shiftUp (N n : ℕ) (u : ℕ → Domain → ℝ) (z : Domain) :
    pressureJet (shiftUp N u n) z=shiftUp N (fun i => pressureJet (u i) z) n := by
  cases n with
  | zero => exact pressureJet_zero z
  | succ n => exact pressureJet_truncate N n u z

theorem pressureJet_assemble (N n : ℕ) (u c : ℕ → Domain → ℝ) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (fun y => u i (z.1,y)) z.2)
    (hc : ∀ i ≤ N, DifferentiableAt ℝ (fun y => c i (z.1,y)) z.2) :
    pressureJet (assemble N u c n) z=
      assemble N (fun i => pressureJet (u i) z) (fun i => pressureJet (c i) z) n := by
  have htr : DifferentiableAt ℝ (fun y => truncate N u n (z.1,y)) z.2 := by
    by_cases hn : n ≤ N
    · simpa only [truncate_of_le N n _ hn] using hu n hn
    · simpa only [truncate_of_gt N n _ (by omega), Pi.zero_apply] using
        (differentiableAt_const (c := (0 : ℝ)))
  have hsh : DifferentiableAt ℝ (fun y => shiftUp N c n (z.1,y)) z.2 := by
    cases n with
    | zero => exact differentiableAt_const (c := (0 : ℝ))
    | succ n =>
      by_cases hn : n ≤ N
      · simpa only [shiftUp, truncate_of_le N n _ hn] using hc n hn
      · simpa only [shiftUp, truncate_of_gt N n _ (by omega), Pi.zero_apply] using
          (differentiableAt_const (c := (0 : ℝ)))
  change pressureJet (truncate N u n+shiftUp N c n) z=_
  rw [pressureJet_add _ _ z htr hsh, pressureJet_truncate, pressureJet_shiftUp]
  rfl

theorem spatialDifferentiable_assemble (N n : ℕ) (u c : ℕ → Domain → E) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (fun y => u i (z.1,y)) z.2)
    (hc : ∀ i ≤ N, DifferentiableAt ℝ (fun y => c i (z.1,y)) z.2) :
    DifferentiableAt ℝ (fun y => assemble N u c n (z.1,y)) z.2 := by
  have htr : DifferentiableAt ℝ (fun y => truncate N u n (z.1,y)) z.2 := by
    by_cases hn : n ≤ N
    · simpa only [truncate_of_le N n _ hn] using hu n hn
    · simpa only [truncate_of_gt N n _ (by omega), Pi.zero_apply] using
        (differentiableAt_const (c := (0 : E)))
  have hsh : DifferentiableAt ℝ (fun y => shiftUp N c n (z.1,y)) z.2 := by
    cases n with
    | zero => exact differentiableAt_const (c := (0 : E))
    | succ n =>
      by_cases hn : n ≤ N
      · simpa only [shiftUp, truncate_of_le N n _ hn] using hc n hn
      · simpa only [shiftUp, truncate_of_gt N n _ (by omega), Pi.zero_apply] using
          (differentiableAt_const (c := (0 : E)))
  exact htr.add hsh

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual scalar pressures whose lifted gradients are smooth L² fields.
The witnesses below are closed under the literal finite packet assembly. -/

noncomputable section

namespace EulerPacketPressure

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Finset EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion EulerPacketCylinderField
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerCylinderScalarPrimitive
  EulerFiniteGrades
open scoped ContDiff

theorem rawGradient_component (κ : ℝ) (m : Space) (p : ScalarField) (z : Domain)
    (i : Fin 3) :
    rawGradient κ m p z i =
      κ * fderiv ℝ (fun y => p (z.1,y)) z.2 (EuclideanSpace.single i 1,0) +
        fderiv ℝ (fun y => p (z.1,y)) z.2 (0,1) * m i := by
  rw [rawGradient,pressureGradient_eq_spatialDual,pressureJet_angle]
  have h := toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1)
    (y := (fderiv ℝ (fun y => p (z.1,y)) z.2).comp (inl ℝ Space ℝ))
  have hi : ((toDual ℝ Space).symm
      ((fderiv ℝ (fun y => p (z.1,y)) z.2).comp (inl ℝ Space ℝ))) i =
      fderiv ℝ (fun y => p (z.1,y)) z.2 (EuclideanSpace.single i 1,0) := by
    simpa only [EuclideanSpace.inner_single_right,conj_trivial,one_mul,comp_apply,inl_apply] using h
  convert! congrArg (fun a : ℝ => κ*a +
    fderiv ℝ (fun y => p (z.1,y)) z.2 (0,1)*m i) hi using 1

theorem rawGradient_zero (κ : ℝ) (m : Space) : rawGradient κ m 0 = 0 := by
  funext z
  simp [rawGradient,pressureGradient,pressureJet_zero]

theorem rawGradient_add (κ : ℝ) (m : Space) (p q : ScalarField) (z : Domain)
    (hp : DifferentiableAt ℝ (fun y => p (z.1,y)) z.2)
    (hq : DifferentiableAt ℝ (fun y => q (z.1,y)) z.2) :
    rawGradient κ m (p+q) z = rawGradient κ m p z + rawGradient κ m q z := by
  ext i
  change rawGradient κ m (p+q) z i = rawGradient κ m p z i + rawGradient κ m q z i
  simp only [rawGradient_component,Pi.add_apply,fderiv_fun_add hp hq,add_apply]
  change κ * (_+_) + (_+_) * m i = (κ*_+_*m i)+(κ*_+_*m i)
  ring

theorem rawGradient_smul (κ : ℝ) (m : Space) (c : ℝ) (p : ScalarField) (z : Domain)
    (hp : DifferentiableAt ℝ (fun y => p (z.1,y)) z.2) :
    rawGradient κ m (c • p) z = c • rawGradient κ m p z := by
  ext i
  change rawGradient κ m (c • p) z i = c * rawGradient κ m p z i
  simp only [rawGradient_component,Pi.smul_apply,fderiv_fun_const_smul hp,smul_apply]
  change κ*(c*_) + (c*_)*m i = c*(κ*_+_*m i)
  ring

theorem rawGradient_sum {ι : Type*} (κ : ℝ) (m : Space) (s : Finset ι)
    (p : ι → ScalarField) (z : Domain)
    (hp : ∀ i ∈ s, DifferentiableAt ℝ (fun y => p i (z.1,y)) z.2) :
    rawGradient κ m (∑ i ∈ s, p i) z = ∑ i ∈ s, rawGradient κ m (p i) z := by
  classical
  ext j
  simp only [WithLp.ofLp_sum,Finset.sum_apply,rawGradient_component,
    fderiv_fun_sum hp,_root_.sum_apply]
  change κ*(∑ i ∈ s, _) + (∑ i ∈ s, _)*m j =
    ∑ i ∈ s, (κ*_+_*m j)
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]

structure GradientWitness (P T κ : ℝ) [Fact (0 < P)] (m : Space) (p : ScalarField) where
  smooth : ∀ t : Icc (0 : ℝ) T, ContDiff ℝ ∞ (fun y => p (t,y))
  field : Field P T (rawGradient κ m p)
  gradient_mem : ∀ t : Icc (0 : ℝ) T, field.path t ∈ gradientSpace P κ m

namespace GradientWitness

variable {P T κ : ℝ} [Fact (0 < P)] {m : Space} {p q : ScalarField}

def congr (G : GradientWitness P T κ m p) (h : p = q) : GradientWitness P T κ m q := h ▸ G

def changeTime {T' : ℝ} (G : GradientWitness P T κ m p) (h : T = T') :
    GradientWitness P T' κ m p := h ▸ G

def zero (P T κ : ℝ) [Fact (0 < P)] (m : Space) : GradientWitness P T κ m 0 where
  smooth _ := contDiff_const
  field := (Field.zero P T).congr (fun _ _ _ => congrFun (rawGradient_zero κ m) _)
  gradient_mem _ := (gradientSpace P κ m).zero_mem

def add (G : GradientWitness P T κ m p) (H : GradientWitness P T κ m q) :
    GradientWitness P T κ m (p+q) where
  smooth t := (G.smooth t).add (H.smooth t)
  field := (G.field.add H.field).congr (fun t x θ =>
    rawGradient_add κ m p q (t,(x,θ))
      ((G.smooth t).differentiable (by simp) _) ((H.smooth t).differentiable (by simp) _))
  gradient_mem t := (gradientSpace P κ m).add_mem (G.gradient_mem t) (H.gradient_mem t)

def smul (G : GradientWitness P T κ m p) (c : ℝ) : GradientWitness P T κ m (c • p) where
  smooth t := (G.smooth t).const_smul c
  field := (G.field.smul c).congr (fun t x θ =>
    rawGradient_smul κ m c p (t,(x,θ)) ((G.smooth t).differentiable (by simp) _))
  gradient_mem t := (gradientSpace P κ m).smul_mem c (G.gradient_mem t)

def finsetSum {ι : Type*} (s : Finset ι) (p : ι → ScalarField)
    (G : ∀ i, GradientWitness P T κ m (p i)) :
    GradientWitness P T κ m (∑ i ∈ s, p i) where
  smooth t := by
    simpa only [Finset.sum_apply] using ContDiff.sum (fun i (_ : i ∈ s) => (G i).smooth t)
  field := (Field.finsetSum s (fun i => rawGradient κ m (p i)) (fun i => (G i).field)).congr
    (fun t x θ => by
      rw [rawGradient_sum κ m s p (t,(x,θ))
        (fun i _ => ((G i).smooth t).differentiable (by simp) _)]
      exact (Finset.sum_apply _ _ _).symm)
  gradient_mem t := by
    change (∑ i ∈ s, (G i).field.path) t ∈ gradientSpace P κ m
    rw [show (∑ i ∈ s, (G i).field.path) t = ∑ i ∈ s, (G i).field.path t from
      map_sum (ContinuousMap.evalCLM ℝ t) _ s]
    exact (gradientSpace P κ m).sum_mem (fun i _ => (G i).gradient_mem t)

def truncateFamily (N : ℕ) (p : ℕ → ScalarField)
    (G : ∀ i, i ≤ N → GradientWitness P T κ m (p i)) (n : ℕ) :
    GradientWitness P T κ m (truncate N p n) := by
  by_cases hn : n ≤ N
  · exact (G n hn).congr (truncate_of_le N n p hn).symm
  · exact (zero P T κ m).congr (truncate_of_gt N n p (by omega)).symm

def assembleFamily (N : ℕ) (p q : ℕ → ScalarField)
    (G : ∀ i, i ≤ N → GradientWitness P T κ m (p i))
    (H : ∀ i, i ≤ N → GradientWitness P T κ m (q i)) :
    (n : ℕ) → GradientWitness P T κ m (assemble N p q n)
  | 0 => (truncateFamily N p G 0).congr (by simp only [assemble,shiftUp,add_zero])
  | n+1 => (truncateFamily N p G (n+1)).add (truncateFamily N q H n)

def evaluateFamily (N : ℕ) (r : ℝ) (p : ℕ → ScalarField)
    (G : ∀ i, GradientWitness P T κ m (p i)) :
    GradientWitness P T κ m (fieldSum N r p) :=
  (finsetSum (range (N+1)) (fun i => r^i • p i) (fun i => (G i).smul (r^i))).congr (by
    funext z
    simp only [fieldSum,evaluate,Finset.sum_apply,Pi.smul_apply])

def compact (p : ScalarField) (q : C(Icc (0 : ℝ) T,CylinderL2 P ℝ))
    (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))
    (he : ∀ (t : Icc (0 : ℝ) T) x θ,
      p (t,(x,θ)) = scalarPointField P q hq t (x,(θ : AddCircle P)))
    (S : Set Space) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0) :
    GradientWitness P T κ m p where
  smooth := scalarRaw_smooth p q hq he
  field := liftedGradientField P p q hq he κ m
  gradient_mem := liftedGradientField_mem P p q hq he κ m S hS hz

end GradientWitness
end EulerPacketPressure

namespace EulerPacketCoordinates

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketPressure
  EulerPacketCylinderField EulerPacketProfileRecursion EulerLiftedGradientSpace
  EulerPacketPointJets

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)
  (k : ℝ) (hk : k ≠ 0) {p : ScalarField}

def pressureField (G : GradientWitness P D.T k⁻¹ D.m₀ p) :
    Field P D.T (coordinatePressure D k p) :=
  (G.field.smul (k^2)).congr (fun t x θ => by
    change k • pressureGradient p (t,(x,θ)) +
      k^2 • ((pressureJet p (t,(x,θ))).2 angleDirection • D.m₀) =
      k^2 • (k⁻¹ • pressureGradient p (t,(x,θ)) +
        (pressureJet p (t,(x,θ))).2 angleDirection • D.m₀)
    simp only [smul_add,smul_smul]
    rw [show k^2*k⁻¹ = k by field_simp [hk]])

theorem pressureField_mem (G : GradientWitness P D.T k⁻¹ D.m₀ p)
    (t : Icc (0 : ℝ) D.T) :
    (pressureField D k hk G).path t ∈ gradientSpace P k⁻¹ D.m₀ :=
  (gradientSpace P k⁻¹ D.m₀).smul_mem (k^2) (G.gradient_mem t)

end EulerPacketCoordinates
end
end EulerChunkUnit


