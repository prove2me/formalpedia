-- Prove2me | solution 1 for CVQKD.Discrete.Instrument.diagonal_roots
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:20.451055+00:00
-- url     : https://prove2.me/submissions/3cb0e059-e4b6-450a-80f3-71978b98b6c1

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_a3.hex_97.Thm_CVQKD_Discrete_exists_branch_root

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (D : Instrument H J E)
open CVQKD.Discrete.Instrument

theorem solution {x : E} (hx : ‖x‖ = 1) :
    ∃ W : J → H →L[ℂ] H, ∀ v, (inner ℂ x (operator (D.emit v) x)).re =
      ∑ j, ‖W j (v j)‖^2 := by
  let φ (j : J) : TC H →ₗ[ℂ] ℂ :=
    { toFun := fun t => inner ℂ x ((block (D.map t) j j).val x)
      map_add' := by
        intro a b
        rw [map_add]
        change inner ℂ x (((crossMap (coord j) (coord j)) (D.map a + D.map b)).val x) = _
        rw [map_add]
        exact inner_add_right _ _ _
      map_smul' := by
        intro a b
        rw [map_smul]
        change inner ℂ x (((crossMap (coord j) (coord j)) (a • D.map b)).val x) = _
        rw [map_smul]
        exact inner_smul_right _ _ _ }
  have ex (j : J) : ∃ W : H →L[ℂ] H, ∀ z, ‖W z‖ ^ 2 = (φ j (rankOneTC z z)).re := by
    refine exists_branch_root (φ j) (fun z => ?_) (fun z => ?_) (fun z => ?_)
    · exact congrArg Complex.im (positive_diagonal_real (branchState_positive D.map D.pos j z) x)
    · exact positive_diagonal_nonneg (branchState_positive D.map D.pos j z) _
    · have hp (i : J) := diagonalBlock_positive i (D.apply_positive (rankOneHermitian_positive z))
      refine (Positive.unit_diagonal_le (hp j) hx).trans ?_
      apply le_trans _ (branchState_sum D.map D.tr z).le
      exact Finset.single_le_sum (f := fun i => (trace (branchState D.map i z)).re)
        (fun i _ => (hp i).trace_nonneg) (Finset.mem_univ j)
  choose W hw using ex
  refine ⟨W,fun v => ?_⟩
  simp only [Instrument.emit,map_sum,sum_apply,inner_sum,Complex.re_sum,hw]
  rfl
