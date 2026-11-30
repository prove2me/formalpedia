-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_EmbHom_res_mul__eed80b42dc89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:54.921409+00:00
-- url     : https://prove2.me/submissions/0266fc87-61eb-4f74-a37e-bc9ae71707d5

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)
omit [DecidableEq κ]
namespace GlobalTheory.ClassFin.EmbHom
theorem _root_.solution (g h : Matrix κ κ A) : res b (g * h) = res b g * res b h := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [res, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]
end GlobalTheory.ClassFin.EmbHom
