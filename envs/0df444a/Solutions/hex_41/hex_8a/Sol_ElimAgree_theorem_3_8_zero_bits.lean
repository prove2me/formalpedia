-- Prove2me | solution 1 for ElimAgree.theorem_3_8_zero_bits
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:36.001483+00:00
-- url     : https://prove2.me/submissions/ae2fb0c9-4e45-40f9-9b7d-89e64bf0d99f

import Mathlib
import Definitions.hex_db.hex_0f.Def_ElimAgree_disjAns

open ElimAgree

theorem solution (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (μ : PMF (ComProt n k))
    (hμ : CostLE μ 0) :
    ∃ Y : Inp n k, (∀ i, (Y i).card ≤ 1) ∧
      ENNReal.ofReal ((1 / 2) ^ k) ≤ comErr disjAns μ (fun _ => Finset.univ) Y := by
  let a : Fin n := ⟨0, hn⟩
  let X : Inp n k := fun _ => Finset.univ
  let Y : (Fin k → Bool) → Inp n k := fun v i => if v i then ∅ else {a}
  have ans (v : Fin k → Bool) : disjAns X (Y v) = v := by
    funext i
    cases h : v i <;> simp [disjAns, X, Y, h, Finset.disjoint_singleton_right]
  let E (v : Fin k → Bool) : Set (ComProt n k) :=
    {T | comFails (T.eval X (Y v)) X (Y v) (disjAns X (Y v))}
  have cover : μ.toOuterMeasure (⋃ v, E v) = 1 := by
    apply (μ.toOuterMeasure_apply_eq_one_iff _).2
    intro T hT
    have hd := hμ T hT
    cases T with
    | alice | bob => simp [OneOfManyCC.Protocol.depth] at hd
    | leaf l =>
      let v := l.outA X
      refine Set.mem_iUnion.mpr ⟨v, ?_⟩
      change comFails l X (Y v) (disjAns X (Y v))
      rw [ans]
      by_cases h : l.outA X = l.outB (Y v)
      · exact Or.inr ⟨rfl, h.symm⟩
      · exact Or.inl h
  have total : (∑ _v : Fin k → Bool, ENNReal.ofReal ((1 / 2) ^ k)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num
  have bound := total.le.trans (cover.ge.trans
    (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure E))
  obtain ⟨v, _, hv⟩ := ENNReal.exists_le_of_sum_le Finset.univ_nonempty bound
  refine ⟨Y v, ?_, hv⟩
  intro i
  simp only [Y]
  split <;> simp
