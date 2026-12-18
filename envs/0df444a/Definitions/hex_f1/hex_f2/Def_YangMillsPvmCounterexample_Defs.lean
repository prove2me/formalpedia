-- Prove2me | Definitions.hex_f1.hex_f2.Def_YangMillsPvmCounterexample_Defs
-- name    : YangMillsPvmCounterexample_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T08:04:44.737548+00:00
-- url     : https://prove2.me/theorems/f1f238a3-2402-59a9-a2ae-f2a1e9f8abae
-- title:
--   Nonmeasurable projection replacement
-- statement:
--   A concrete replacement of a nonmeasurable projection by a non-idempotent operator together with proof that a nonmeasurable subset of the reals exists. The upstream measurable PVM laws are preserved, but the arbitrary upstream function cannot be used with the full all-set `Data` interface.
-- source:
--   Counterexample construction for the real-PVM data interface, using a standard CFC PVM on the complex Hilbert line and a cardinality separation between Borel and power sets.

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
import Definitions.hex_bd.hex_f3.Def_Spectral_Spectral_Existence
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Real.Cardinality

open scoped Cardinal BigOperators ComplexConjugate
open Cardinal Function Set MeasureTheory

namespace YangMills.SpectralAudit.PvmCounterexample

/-- There is a Borel-nonmeasurable subset of `ℝ`. This avoids having to
construct a Vitali set: there are only `𝔠` Borel sets but `2 ^ 𝔠` subsets. -/
theorem exists_nonmeasurable_real : ∃ A : Set ℝ, ¬ MeasurableSet A := by
  classical
  by_contra h
  have hall : ∀ A : Set ℝ, MeasurableSet A := by
    intro A
    by_contra hA
    exact h ⟨A, hA⟩
  have hle : #(Set ℝ) ≤ #{A : Set ℝ // MeasurableSet A} :=
    Cardinal.mk_le_of_injective
      (f := fun A => (⟨A, hall A⟩ : {A : Set ℝ // MeasurableSet A}))
      (fun _ _ hAB => congrArg Subtype.val hAB)
  have hborel : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range Iio) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)
  have hcard : #{A : Set ℝ // MeasurableSet A} ≤ 𝔠 := by
    change #{A : Set ℝ // @MeasurableSet ℝ (inferInstance) A} ≤ 𝔠
    rw [hborel]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      (Cardinal.mk_range_le.trans_eq Cardinal.mk_real)
  have hpow : #(Set ℝ) = 2 ^ 𝔠 := by
    rw [Cardinal.mk_set, Cardinal.mk_real]
  rw [hpow] at hle
  exact (Cardinal.cantor 𝔠).not_ge (hle.trans hcard)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

private theorem ne_of_measurable {A S : Set ℝ} (hA : ¬ MeasurableSet A)
    (hS : MeasurableSet S) : S ≠ A := by
  intro h
  subst S
  exact hA hS

/-- Replace `p.proj A` by an arbitrary continuous linear map `Q`. If `A` is
nonmeasurable, this is again an upstream `PVM`: every law which could see the
replacement has a measurability premise. -/
noncomputable def updatedPVM (p : PVM E) (A : Set ℝ) (hA : ¬ MeasurableSet A)
    (Q : E →L[ℂ] E) : PVM E where
  proj := Function.update p.proj A Q
  isOrthogonalProjection S hS := by
    rw [Function.update_of_ne (ne_of_measurable hA hS)]
    exact p.isOrthogonalProjection S hS
  empty := by
    rw [Function.update_of_ne (ne_of_measurable hA MeasurableSet.empty)]
    exact p.empty
  univ := by
    rw [Function.update_of_ne (ne_of_measurable hA MeasurableSet.univ)]
    exact p.univ
  inter S T hS hT := by
    rw [Function.update_of_ne (ne_of_measurable hA (hS.inter hT)),
      Function.update_of_ne (ne_of_measurable hA hS),
      Function.update_of_ne (ne_of_measurable hA hT)]
    exact p.inter S T hS hT
  countably_additive S hS hpair x := by
    have hSn : ∀ i, S i ≠ A := fun i => ne_of_measurable hA (hS i)
    have hU : (⋃ i, S i) ≠ A := ne_of_measurable hA (MeasurableSet.iUnion hS)
    simp_rw [Function.update_of_ne (hSn _)]
    rw [Function.update_of_ne hU]
    exact p.countably_additive S hS hpair x

@[simp] theorem updatedPVM_proj_at (p : PVM E) (A : Set ℝ)
    (hA : ¬ MeasurableSet A) (Q : E →L[ℂ] E) :
    (updatedPVM p A hA Q).proj A = Q := by
  exact Function.update_self A Q p.proj

@[simp] theorem updatedPVM_proj_of_measurable (p : PVM E) (A S : Set ℝ)
    (hA : ¬ MeasurableSet A) (hS : MeasurableSet S) (Q : E →L[ℂ] E) :
    (updatedPVM p A hA Q).proj S = p.proj S := by
  exact Function.update_of_ne (ne_of_measurable hA hS) Q p.proj

/-- A nontrivial genuine upstream PVM on `ℂ`, pulled back from the normal
continuous functional calculus of the identity. -/
noncomputable def basePVM : PVM ℂ :=
  normalCfcPVM (1 : ℂ →L[ℂ] ℂ)
    ((isStarNormal_iff _).2 (by simp)) (fun _ => 0) measurable_const

/-- A definite nonmeasurable set used in the concrete counterexample. -/
noncomputable def badSet : Set ℝ := Classical.choose exists_nonmeasurable_real

theorem badSet_not_measurable : ¬ MeasurableSet badSet :=
  (Classical.choose_spec exists_nonmeasurable_real)

/-- A genuine upstream PVM whose direct projection assignment cannot be the
`E` field of the accepted all-set `Data`. -/
noncomputable def badPVM : PVM ℂ :=
  updatedPVM basePVM badSet badSet_not_measurable ((2 : ℂ) • 1)


