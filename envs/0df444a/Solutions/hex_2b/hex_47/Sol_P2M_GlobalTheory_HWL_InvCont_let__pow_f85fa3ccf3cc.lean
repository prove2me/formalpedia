-- Prove2me | solution 1 for P2M_GlobalTheory_HWL_InvCont_let__pow_f85fa3ccf3cc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:19.817728+00:00
-- url     : https://prove2.me/submissions/d040286c-0c02-4c52-9a2e-42e3eaa6d767

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {O L : Type} [CommRing O] [Field L] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L] [Algebra O L]
  [IsScalarTower ℤ_[l] O L]
omit [Fact l.Prime] [Algebra ℤ_[l] O]
theorem solution (n : ℕ) (φ : O⟦X⟧ →ₐ[O] O⟦X⟧) (q : O⟦X⟧) (hq : X * q = (1 + X) ^ l - 1) (hφ : φ X = X * q)
    (j : ℕ) : ∀ k, (letφ (n := n) φ ^ j) (fun _ => q) k = ∑ i ∈ Finset.range l, ((1 + X) ^ l ^ j) ^ i := by
  induction j with
  | zero =>
    intro k
    refine X_mul_cancel ?_
    have h := geom_sum_mul (1 + X : PowerSeries O) l
    simp only [pow_zero, pow_one, AlgHom.one_apply]
    rw [hq]
    linear_combination -h
  | succ j ih =>
    intro k
    rw [pow_succ', AlgHom.mul_apply]
    change φ ((letφ (n := n) φ ^ j) (fun _ => q) (k - 1)) = _
    rw [ih, map_sum]
    simp only [map_pow, map_add, map_one, hφ, hq, add_sub_cancel, ← pow_mul, pow_succ', mul_assoc]
