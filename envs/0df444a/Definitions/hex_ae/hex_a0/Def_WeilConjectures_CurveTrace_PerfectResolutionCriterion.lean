-- Prove2me | Definitions.hex_ae.hex_a0.Def_WeilConjectures_CurveTrace_PerfectResolutionCriterion
-- name    : WeilConjectures_CurveTrace_PerfectResolutionCriterion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:06.753851+00:00
-- url     : https://prove2.me/theorems/aea06f58-d94a-52ac-829f-c629553fcbbf
-- title:
--   A criterion for an augmented complex to be a resolution
-- statement:
--   Let $K$ be a cochain complex indexed by $\mathbb N$ in an abelian category, $A$ an object and $u:A\to K^0$ with $u\,d^0=0$. `augmentation K A u hu`: $A[0]\to K$ is the induced map (degree $0$ component $u$). If $u$ is a kernel of $d^0$ and $K$ is exact in every degree $q+1$, then the augmentation is a quasi-isomorphism.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.SingleHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A criterion for an augmented complex to be a resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.ResolutionCriterion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C]
  (K : CochainComplex C ℕ) (A : C) (u : A ⟶ K.X 0) (hu : u ≫ K.d 0 1 = 0)

/-- The map `A[0] ⟶ K` with degree-`0` component `u`. -/
def augmentation : (CochainComplex.single₀ C).obj A ⟶ K :=
  (CochainComplex.fromSingle₀Equiv K A).symm ⟨u, hu⟩

@[simp] theorem augmentation_zero : (augmentation K A u hu).f 0 = u := by
  simp [augmentation]

theorem quasiIso (hk : IsLimit (KernelFork.ofι u hu)) (he : ∀ q : ℕ, K.ExactAt (q + 1)) :
    QuasiIso (augmentation K A u hu) := by
  rw [quasiIso_iff]
  intro q
  cases q with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff,
      ShortComplex.quasiIso_iff_isIso_liftCycles _ (by simp) (by simp) (by simp)]
    let S := K.sc' 0 0 1
    have heq : S.liftCycles u hu = (S.isoCyclesOfIsLimit hk).hom := by
      apply (cancel_mono S.iCycles).1
      simp
    have hh : IsIso (S.liftCycles u hu) := by rw [heq]; infer_instance
    simpa only [HomologicalComplex.shortComplexFunctor'_map_τ₂, augmentation_zero] using hh
  | succ q =>
    exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2 (he q)

end WeilConjectures.CurveTrace.ResolutionCriterion


