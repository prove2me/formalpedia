-- Prove2me | solution 1 for RSCapacity.ListDecoding.Supplement.hyperplane_intersection
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:13:18.528381+00:00
-- url     : https://prove2.me/submissions/3a316242-29fd-49cf-8034-a82f158c61ef

import Definitions.hex_44.hex_53.Def_RSCapacity_ListDecoding_Supplement_ProximityGaps
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

open Polynomial RSCapacity.ListDecoding RSCapacity.ListDecoding.Supplement

theorem solution {F : Type} [Field F] [Fintype F] {n : ℕ} (k : ℕ)
    (α u v : Fin n → F) (hα : Function.Injective α)
    (ζ₀ : F) (f₀ : Polynomial F) (hf₀ : f₀.degree < (k : WithBot ℕ))
    (T : Finset (Fin n)) (hT : T ⊆ agreementSet α (u + ζ₀ • v) f₀) (hTcard : T.card = k)
    (g h : Polynomial F) (hg : g.degree < (k : WithBot ℕ)) (hh : h.degree < (k : WithBot ℕ))
    (hgT : ∀ t ∈ T, evaluation α g t = u t) (hhT : ∀ t ∈ T, evaluation α h t = v t)
    (i : Fin n) (hi : i ∈ agreementSet α (u + ζ₀ • v) f₀)
    (hiS : i ∉ correlatedAgreementSet α u v g h) :
    (⋂ j ∈ insert i T, lineHyperplane k α u v j) = {(ζ₀, f₀)} := by
  classical
  have fit (z : F) (p : Polynomial F) (hp : p.degree < (k : WithBot ℕ))
      (ht : ∀ j ∈ T, evaluation α p j = (u + z • v) j) : p = g + z • h := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq T hα.injOn
    · simpa [hTcard] using hp
    · rw [hTcard]
      exact degree_add_le _ _ |>.trans_lt (max_lt hg ((degree_smul_le z h).trans_lt hh))
    · intro j hj
      change p.eval (α j) = (g + z • h).eval (α j)
      rw [eval_add, eval_smul]
      exact (ht j hj).trans (congrArg₂ (· + ·) (hgT j hj).symm
        (congrArg (z • ·) (hhT j hj).symm))
  have base (j : Fin n) (hj : j ∈ insert i T) : evaluation α f₀ j = (u + ζ₀ • v) j := by
    have hm : j ∈ agreementSet α (u + ζ₀ • v) f₀ := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hT hj
    exact (Finset.mem_filter.mp hm).2
  have hbase := fit ζ₀ f₀ hf₀ fun j hj => base j (Finset.mem_insert_of_mem hj)
  ext ⟨z, p⟩
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hall
    have atI := hall i (Finset.mem_insert_self i T)
    have hp := fit z p atI.1 fun j hj => (hall j (Finset.mem_insert_of_mem hj)).2
    have hzEq : evaluation α p i = (u + z • v) i := atI.2
    have hbaseEq := base i (Finset.mem_insert_self i T)
    rw [hp] at hzEq
    rw [hbase] at hbaseEq
    simp only [evaluation, eval_add, eval_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzEq hbaseEq
    have hz : z = ζ₀ := by
      by_contra hne
      have hprod : (z - ζ₀) * (h.eval (α i) - v i) = 0 := by linear_combination hzEq - hbaseEq
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
      rw [he] at hzEq
      exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_right_cancel hzEq, he⟩)
    subst z
    exact Prod.ext rfl (hp.trans hbase.symm)
  · intro heq j hj
    rw [heq]
    exact ⟨hf₀, base j hj⟩
