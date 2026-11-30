-- Prove2me | solution 1 for GlobalTheory.ClassFin.ev_map_complexAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:14:23.14062+00:00
-- url     : https://prove2.me/submissions/bdb276d1-3733-41dc-96b8-ee76ee80ce4b

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalEquationsWeilRestrictionStatement
import Definitions.hex_50.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHomStatement
import Definitions.hex_05.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRatZariskiClosurePointsIffOfIsReducedStatement
import Definitions.hex_14.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQGroupWeilRestriction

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
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution {ι : Type} (f : MvPolynomial (ι × ι) ℚ)
    (g : Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) : ev f (g.map σ) = σ (ev f g) := by
  unfold ev
  have h := MvPolynomial.comp_aeval (f := fun ij : ι × ι => g ij.1 ij.2) (σ.toRingHom.toRatAlgHom)
  have h2 := DFunLike.congr_fun h f
  simp only [AlgHom.comp_apply, RingHom.toRatAlgHom_apply] at h2
  exact h2.symm
end GlobalTheory.ClassFin
