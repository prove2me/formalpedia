-- Prove2me | solution 1 for CVQKD.Components.hermitian_eq_of_occupationEntries
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:31.998839+00:00
-- url     : https://prove2.me/submissions/906e90b5-fa79-4a85-aaa5-4a077c537884

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution {M : Type*} [DecidableEq M]
    {T U : HermitianTC (Space M)}
    (h : ∀ a b : Occupation M, operator T (occupationKet b) a = operator U (occupationKet b) a) :
    T = U := by
  have hk (b : Occupation M) : operator T (occupationKet b) = operator U (occupationKet b) := by
    apply lp.ext
    funext a
    exact h a b
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext a
  calc
    operator T v a = inner ℂ (occupationKet a) (operator T v) :=
      (occupationKet_inner_vector a (operator T v)).symm
    _ = inner ℂ (operator T (occupationKet a)) v := by
      simpa only [operator_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left (operator T) v (occupationKet a)).symm
    _ = inner ℂ (operator U (occupationKet a)) v := by rw [hk]
    _ = inner ℂ (occupationKet a) (operator U v) := by
      simpa only [operator_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left (operator U) v (occupationKet a))
    _ = operator U v a := occupationKet_inner_vector a (operator U v)
