-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.iidConsecutiveBlockSums
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:31:19.057901+00:00
-- url     : https://prove2.me/submissions/b9dffc89-2004-436a-80f4-cf92f5724417

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (k : Nat) (hk : 0 < k) :
    let B := fun j w => ∑ i ∈ Finset.range k, Z (j*k+i) w
    (∀ j, Measurable (B j)) ∧ iIndepFun B P ∧
      (∀ j, P.map (B j) = P.map (B 0)) ∧
      (∀ m w, ∑ j ∈ Finset.range m, B j w = ∑ i ∈ Finset.range (m*k), Z i w) := by
  classical
  let B := fun j w => ∑ i ∈ Finset.range k, Z (j*k+i) w
  let A : Nat → Omega → (Fin k → Real) := fun j w i => Z (j*k+i.val) w
  let F := P.map (Z 0)
  let : IsProbabilityMeasure F := Measure.isProbabilityMeasure_map (hm 0).aemeasurable
  have hmA (j : Nat) : Measurable (A j) := measurable_pi_lambda _ fun i => hm _
  let g : Nat × Fin k → Nat := fun p => p.1*k+p.2.val
  have hg : Function.Injective g := by
    intro p q hpq
    have h1 := p.2.isLt
    have h2 := q.2.isLt
    have hd (j : Nat) (i : Fin k) : (j*k+i.val)/k=j := by
      rw [Nat.mul_comm j k, Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i.isLt, zero_add]
    have hfst : p.1=q.1 := by
      change p.1*k+p.2.val=q.1*k+q.2.val at hpq
      simpa only [hd] using congrArg (fun n : Nat => n/k) hpq
    apply Prod.ext hfst
    apply Fin.ext
    change p.1*k+p.2.val=q.1*k+q.2.val at hpq
    rw [hfst] at hpq
    omega
  have hflat : P.map (fun w (p : Nat × Fin k) => Z (g p) w) =
      Measure.infinitePi (fun _ : Nat × Fin k => F) := by
    rw [(hi.precomp hg).map_fun_eq_infinitePi_map (fun p => hm (g p))]
    congr 1
    funext p
    exact hId _
  have hjoint : P.map (fun w j => A j w) =
      Measure.infinitePi (fun _ : Nat => Measure.infinitePi (fun _ : Fin k => F)) := by
    have he : (fun w j => A j w) =
        (MeasurableEquiv.curry Nat (Fin k) Real) ∘ (fun w (p : Nat × Fin k) => Z (g p) w) := rfl
    rw [he, ← Measure.map_map (MeasurableEquiv.curry Nat (Fin k) Real).measurable
      (measurable_pi_lambda _ fun p => hm (g p)), hflat]
    exact Measure.infinitePi_map_curry (fun (_ : Nat) (_ : Fin k) => F)
  have hA (j : Nat) : P.map (A j) = Measure.infinitePi (fun _ : Fin k => F) := by
    have he : A j = (fun f : Nat → Fin k → Real => f j) ∘ (fun w i => A i w) := rfl
    rw [he, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_lambda _ hmA),
      hjoint, Measure.infinitePi_map_eval]
  have hiA : iIndepFun A P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmA).2
    simpa only [hA] using hjoint
  let f : (Fin k → Real) → Real := fun z => ∑ i, z i
  have hmf : Measurable f := by fun_prop
  have hBA (j : Nat) : B j = f ∘ A j := by
    funext w
    change (∑ i ∈ Finset.range k, Z (j*k+i) w) = ∑ i : Fin k, Z (j*k+i.val) w
    exact (Fin.sum_univ_eq_sum_range (fun i : Nat => Z (j*k+i) w) k).symm
  change (∀ j, Measurable (B j)) ∧ iIndepFun B P ∧ _ ∧ _
  refine ⟨fun j => hBA j ▸ hmf.comp (hmA j), ?_, ?_, ?_⟩
  · change iIndepFun B P
    have he : B = fun j => f ∘ A j := funext hBA
    rw [he]
    exact hiA.comp (fun _ => f) (fun _ => hmf)
  · intro j
    change P.map (B j) = P.map (B 0)
    rw [hBA j, hBA 0, ← Measure.map_map hmf (hmA j),
      ← Measure.map_map hmf (hmA 0), hA j, hA 0]
  · intro m w
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
