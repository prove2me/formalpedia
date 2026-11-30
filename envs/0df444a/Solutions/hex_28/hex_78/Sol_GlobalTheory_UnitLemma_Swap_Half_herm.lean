-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:49:32.969043+00:00
-- url     : https://prove2.me/submissions/fb17c92c-da5f-436f-ba36-38932be1a085

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_41.hex_f0.Thm_GlobalTheory_UnitLemma_Basic_trace_sigma
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
open GlobalTheory.UnitLemma.Swap.Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
namespace GlobalTheory.UnitLemma.Swap.Half
theorem _root_.solution (h : Half B e π) (y z : B.A) : B.herm 1 y z =
    Algebra.traceForm K.E C (π (B.σ z)) (π y) + K.c (Algebra.traceForm K.E C (π (B.σ y)) (π z)) := by
  have key : ∀ w : B.A, Algebra.trace K.E B.A w =
      Algebra.trace K.E C (π w) + K.c (Algebra.trace K.E C (π (B.σ w))) := by
    intro w
    have h3 : Algebra.trace K.E B.A (B.σ e * w) = K.c (Algebra.trace K.E B.A (e * B.σ w)) := by
      have : B.σ e * w = B.σ (e * B.σ w) := by rw [map_mul, B.σ_σ]
      rw [this, GlobalTheory.UnitLemma.Basic.trace_sigma B]
    calc Algebra.trace K.E B.A w = Algebra.trace K.E B.A (e * w) + Algebra.trace K.E B.A (B.σ e * w) := by
          rw [← map_add, ← add_mul, h.swap, one_mul]
    _ = _ := by rw [h.tr, h3, h.tr]
  show Algebra.trace K.E B.A (1 * y * B.σ z) = _
  rw [one_mul, key, Algebra.traceForm_apply, Algebra.traceForm_apply]
  simp only [map_mul, B.σ_σ]
  rw [mul_comm (π y)]
end GlobalTheory.UnitLemma.Swap.Half
