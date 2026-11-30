-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.coord_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:54:05.364366+00:00
-- url     : https://prove2.me/submissions/b58f613b-719b-4b67-8946-6e7435d5c4d7

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open scoped TensorProduct
variable {F E B : Type} [Field F] [Field E] [Algebra F E] [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
theorem emb_coord_aux (x : E ⊗[F] B) : emb b (coord b x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [emb]
  | tmul e a =>
    simp only [emb, coord, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.sum_repr]
  | add x y hx hy =>
    simp only [emb, map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]

theorem solution : Function.Injective (coord b : E ⊗[F] B → ι → B) := by
  exact Function.LeftInverse.injective (emb_coord_aux b)

