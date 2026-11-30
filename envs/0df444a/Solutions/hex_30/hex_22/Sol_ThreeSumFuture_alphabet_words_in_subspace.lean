-- Prove2me | solution 1 for ThreeSumFuture.alphabet_words_in_subspace
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T00:17:37.346479+00:00
-- url     : https://prove2.me/submissions/58d5f7ca-a644-4df0-ac43-5aee4ba581c4

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Pi

theorem solution {K I A : Type} [Field K] [Fintype I] [Fintype A] [Nonempty A]
    (encode : A → K) (hencode : Function.Injective encode)
    (V : Submodule K (I → K)) (words : Finset (I → A))
    (hwords : ∀ w ∈ words, (fun i => encode (w i)) ∈ V) :
    words.card ≤ Fintype.card A ^ Module.finrank K V := by
  classical
  let coordinate (i : I) : Module.Dual K V := (LinearMap.proj i).comp V.subtype
  let C := Submodule.span K (Set.range coordinate)
  obtain ⟨basis, hcoord, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range coordinate)
  choose index hindex using hcoord
  let restrict : words → Fin (Module.finrank K C) → A := fun w j => w.val (index j)
  have hinjective : Function.Injective restrict := by
    intro x y hxy
    let u : V := ⟨fun i => encode (x.val i), hwords x.val x.property⟩
    let v : V := ⟨fun i => encode (y.val i), hwords y.val y.property⟩
    let E : Module.Dual K V →ₗ[K] K := Module.Dual.eval K V (u-v)
    have hb : Submodule.span K (Set.range basis) ≤ LinearMap.ker E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hj : x.val (index j) = y.val (index j) := congrFun hxy j
      rw [← hindex j]
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrArg encode hj))
    apply Subtype.ext
    funext i
    apply hencode
    have hi : coordinate i ∈ Submodule.span K (Set.range basis) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hb hi))
  have hcard := Fintype.card_le_of_injective restrict hinjective
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
  have hdim : Module.finrank K C ≤ Module.finrank K V :=
    C.finrank_le.trans_eq (Subspace.dual_finrank_eq)
  exact hcard.trans (Nat.pow_le_pow_right Fintype.card_pos hdim)
