-- Prove2me | solution 1 for GlobalTheory.Mum.FibreReg.regular_quotient
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:25:56.86353+00:00
-- url     : https://prove2.me/submissions/d0992892-f9b8-4ce3-b744-89d54b93920a

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatio
import Definitions.hex_8e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGenerated
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueIsIntegralOfIntegralAtPoints
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_a2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemNearFibreOfGenericPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.FibreReg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
theorem _root_.solution (c : B) (p : Ideal A)
    (hc : ∀ b : B, c * b ∈ p.map (algebraMap A B) → b ∈ p.map (algebraMap A B))
    {N : Type} [AddCommGroup N] [Module A N] (e : N ≃ₗ[A] A ⧸ p) :
    ∀ z : B ⊗[A] N, c • z = 0 → z = 0 := by
  intro z hz
  let F : B ⊗[A] N ≃ₗ[B] B ⧸ p.map (algebraMap A B) :=
    (LinearEquiv.baseChange (R := A) (A := B) (M := N) (N := A ⧸ p) e).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B p).symm.toLinearEquiv
  have hz' : c • F z = 0 := by rw [← F.map_smul, hz, F.map_zero]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (F z)
  have hcb : Ideal.Quotient.mk (p.map (algebraMap A B)) (c * b) = 0 := by
    rw [map_mul, hb, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]; exact hz'
  have := hc b (Ideal.Quotient.eq_zero_iff_mem.mp hcb)
  apply F.injective
  rw [map_zero, ← hb]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr this
