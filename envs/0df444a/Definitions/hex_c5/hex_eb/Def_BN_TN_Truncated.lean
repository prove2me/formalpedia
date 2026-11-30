-- Prove2me | Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
-- name    : BN_TN_Truncated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:00:47.36502+00:00
-- url     : https://prove2.me/theorems/c5eb2605-e98b-590d-ae1a-dc24dca20a58
-- title:
--   Truncated
-- statement:
--   Definitions and structural lemmas for Truncated, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply

set_option autoImplicit true
namespace BN
open Matrix
variable {ι κ : Type*}
def unrestrictedSquare (a : ι → ℝ) (t : κ → ℝ) : Matrix ι κ ℝ :=
  fun i j => (t j - a i) ^ 2
def truncatedSquare (a : ι → ℝ) (t : κ → ℝ) : Matrix ι κ ℝ :=
  fun i j => (max (t j - a i) 0) ^ 2
@[simp] lemma unrestrictedSquare_apply (a : ι → ℝ) (t : κ → ℝ) (i : ι) (j : κ) :
    unrestrictedSquare a t i j = (t j - a i) ^ 2 :=
  rfl
@[simp] lemma truncatedSquare_apply (a : ι → ℝ) (t : κ → ℝ) (i : ι) (j : κ) :
    truncatedSquare a t i j = (max (t j - a i) 0) ^ 2 :=
  rfl
def unrestrictedSquareLeft (a : ι → ℝ) : Matrix ι (Fin 3) ℝ :=
  fun i => ![1, a i, a i ^ 2]
def unrestrictedSquareRight (t : κ → ℝ) : Matrix (Fin 3) κ ℝ :=
  fun k j => ![t j ^ 2, -2 * t j, 1] k
def finLast (k : ℕ) [NeZero k] : Fin k :=
  ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
open Finset Filter Metric
noncomputable section
def stepKernel (a : ι → ℝ) (t : κ → ℝ) : Matrix ι κ ℝ :=
  fun i j => if a i ≤ t j then (1 : ℝ) else 0
def stepSupport {n : ℕ} (a t : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => a i ≤ t j)
def stepCutoff {n : ℕ} (a t : Fin n → ℝ) (i : Fin n) : ℕ :=
  if h : (stepSupport a t i).Nonempty then ((stepSupport a t i).min' h : ℕ) else n
abbrev StrictMonoFin (k m : ℕ) := {f : Fin k → Fin m // StrictMono f}
noncomputable instance (k m : ℕ) : DecidablePred fun f : Fin k → Fin m => StrictMono f :=
  Classical.decPred _
noncomputable instance (k m : ℕ) : Fintype (StrictMonoFin k m) :=
  Subtype.fintype _
noncomputable def injRearrange {k m : ℕ} {u : Fin k → Fin m} (hu : Function.Injective u) :
    StrictMonoFin k m :=
  ⟨(univ.image u).orderEmbOfFin (by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin]),
    ((univ.image u).orderEmbOfFin _).strictMono⟩
lemma injRearrange_mem {k m : ℕ} {u : Fin k → Fin m} (hu : Function.Injective u) (i : Fin k) :
    ∃ j, (injRearrange hu).1 j = u i := by
  have : u i ∈ Set.range (injRearrange hu).1 := by
    change u i ∈ Set.range ((univ.image u).orderEmbOfFin _)
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem _ (mem_univ _)
  exact this
noncomputable def injPerm {k m : ℕ} {u : Fin k → Fin m} (hu : Function.Injective u) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i => Classical.choose (injRearrange_mem hu i)) <| by
    have hspec : ∀ i, (injRearrange hu).1 (Classical.choose (injRearrange_mem hu i)) = u i :=
      fun i => Classical.choose_spec (injRearrange_mem hu i)
    have hinj : Function.Injective fun i => Classical.choose (injRearrange_mem hu i) := by
      intro i i' h
      apply hu
      have := congrArg (injRearrange hu).1 h
      rw [hspec i, hspec i'] at this
      exact this
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
lemma inj_eq_rearrange_comp {k m : ℕ} {u : Fin k → Fin m} (hu : Function.Injective u) :
    u = (injRearrange hu).1 ∘ injPerm hu := by
  funext i
  have hπ : injPerm hu i = Classical.choose (injRearrange_mem hu i) := rfl
  rw [Function.comp_apply, hπ]
  exact (Classical.choose_spec (injRearrange_mem hu i)).symm
lemma image_comp_perm {k m : ℕ} (S : Fin k → Fin m) (π : Equiv.Perm (Fin k)) :
    univ.image (S ∘ π) = univ.image S := by
  ext x
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨π i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨π.symm i, by simp⟩
lemma injRearrange_comp {k m : ℕ} (S : StrictMonoFin k m) (π : Equiv.Perm (Fin k)) :
    injRearrange (S.2.injective.comp π.injective) = S := by
  have hu : Function.Injective (S.1 ∘ π) := S.2.injective.comp π.injective
  apply Subtype.ext
  refine (StrictMono.range_inj (injRearrange hu).2 S.2).1 ?_
  have h1 : Set.range (injRearrange hu).1 = ((univ.image (S.1 ∘ π) : Finset _) : Set _) := by
    simp only [injRearrange]
    exact range_orderEmbOfFin _ _
  have h2 : Set.range S.1 = ((univ.image S.1 : Finset _) : Set _) := by
    ext x; simp [Set.mem_range]
  rw [h1, h2, image_comp_perm]
lemma injPerm_comp {k m : ℕ} (S : StrictMonoFin k m) (π : Equiv.Perm (Fin k)) :
    injPerm (S.2.injective.comp π.injective) = π := by
  have hu : Function.Injective (S.1 ∘ π) := S.2.injective.comp π.injective
  have hS : (injRearrange hu).1 = S.1 := congrArg Subtype.val (injRearrange_comp S π)
  refine Equiv.ext fun i => ?_
  apply S.2.injective
  calc S.1 (injPerm hu i)
      = (injRearrange hu).1 (injPerm hu i) := by rw [hS]
    _ = (S.1 ∘ π) i := (congrFun (inj_eq_rearrange_comp hu) i).symm
    _ = S.1 (π i) := rfl
noncomputable def equivInjOfStrictMono (k m : ℕ) :
    StrictMonoFin k m × Equiv.Perm (Fin k) ≃
      {u : Fin k → Fin m // Function.Injective u} where
  toFun := fun p => ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun := fun u => (injRearrange u.2, injPerm u.2)
  left_inv := fun p =>
    Prod.ext (injRearrange_comp p.1 p.2) (injPerm_comp p.1 p.2)
  right_inv := fun u => Subtype.ext (inj_eq_rearrange_comp u.2).symm
noncomputable def valuesFinset {r c : ℕ} (a : Fin r → ℝ) (t : Fin c → ℝ) : Finset ℝ :=
  univ.image a ∪ univ.image t
lemma valuesFinset_nonempty {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) :
    (valuesFinset a t).Nonempty :=
  ⟨a ⟨0, hr⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩
noncomputable def gridXMin {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) : ℝ :=
  (valuesFinset a t).min' (valuesFinset_nonempty hr a t) - 1
noncomputable def gridXMax {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) : ℝ :=
  (valuesFinset a t).max' (valuesFinset_nonempty hr a t) + 1
noncomputable def gridDelta {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (N : ℕ) : ℝ :=
  (gridXMax hr a t - gridXMin hr a t) / N
noncomputable def gridPt {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  gridXMin hr a t + k.val * gridDelta hr a t N
noncomputable def gridH1 {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (N : ℕ) :
    Matrix (Fin r) (Fin (N + 1)) ℝ :=
  stepKernel a (gridPt hr a t N)
noncomputable def gridH2 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  stepKernel (fun k : Fin (N + 1) => (k.val : ℝ)) (fun ℓ => (ℓ.val : ℝ))
noncomputable def gridH3 {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin c) ℝ :=
  stepKernel (gridPt hr a t N) t
noncomputable def gridD {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  diagonal fun _ => gridDelta hr a t N
noncomputable def gridK {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (N : ℕ) :
    Matrix (Fin r) (Fin c) ℝ :=
  gridH1 hr a t N * gridD hr a t N * gridH2 N * gridD hr a t N * gridH3 hr a t N
noncomputable def gridSupport {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) (i : Fin r) (j : Fin c) : Finset (Fin (N + 1)) :=
  univ.filter (fun k => a i ≤ gridPt hr a t N k ∧ gridPt hr a t N k ≤ t j)
end
end BN


