-- Prove2me | Definitions.hex_16.hex_a9.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveNormSplit
-- name    : WeilConjectures_PoincareDuality_TraceFKChartCurveNormSplit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:22.357411+00:00
-- url     : https://prove2.me/theorems/16a9c410-def1-53d4-9ee5-95be111edd9f
-- title:
--   The norm of a finite product of algebras
-- statement:
--   For a field $K$ and a finite family of finite $K$-algebras $B_i$, the norm on $\prod_iB_i$ is the product of the norms of the factors (`chartNorm_pi`).
-- source:
--   SGA 4, Exp. XVII, 6.3.18.2 and Exp. XVIII, 1.1.5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_a6.hex_06.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveNormFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm of a finite product of algebras -/

noncomputable section

open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem chartNorm_mulSingle {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    [∀ i, Module.Finite K (B i)] (i : ι) (x : B i) :
    Algebra.norm K (Pi.mulSingle i x) = Algebra.norm K x := by
  let V := ∀ j : {j // j ≠ i}, B j
  let e : (∀ j, B j) ≃ₗ[K] B i × V :=
    { toEquiv := Equiv.piSplitAt i B
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f := Algebra.lmul K (∀ j, B j) (Pi.mulSingle i x)
  let g := Algebra.lmul K (B i) x
  have hf : (e : (∀ j, B j) →ₗ[K] B i × V) ∘ₗ f ∘ₗ
      (e.symm : B i × V →ₗ[K] (∀ j, B j)) = LinearMap.prodMap g (LinearMap.id (R := K)) := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    change e (f (e.symm (e y))) = LinearMap.prodMap g LinearMap.id (e y)
    rw [LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · change (Pi.mulSingle i x) i * y i = x * y i
      rw [Pi.mulSingle_eq_same]
    · funext j
      change (Pi.mulSingle i x) j.val * y j.val = y j.val
      rw [Pi.mulSingle_eq_of_ne j.property, one_mul]
  change f.det = g.det
  rw [← LinearMap.det_conj f e, hf, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

theorem chartNorm_pi {K ι : Type*} [Field K] [Fintype ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    [∀ i, Module.Finite K (B i)] (x : ∀ i, B i) :
    Algebra.norm K x = ∏ i, Algebra.norm K (x i) := by
  classical
  calc
    Algebra.norm K x = Algebra.norm K (∏ i, Pi.mulSingle i (x i)) :=
      congrArg (Algebra.norm K) (Finset.univ_prod_mulSingle x).symm
    _ = ∏ i, Algebra.norm K (x i) := by
      rw [map_prod]
      exact Finset.prod_congr rfl (fun i _ ↦ chartNorm_mulSingle B i (x i))

end WeilConjectures.PoincareDuality.TraceFK


