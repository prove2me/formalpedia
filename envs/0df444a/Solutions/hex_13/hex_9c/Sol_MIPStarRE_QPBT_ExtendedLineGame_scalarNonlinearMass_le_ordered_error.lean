-- Prove2me | solution 1 for MIPStarRE.QPBT.ExtendedLineGame.scalarNonlinearMass_le_ordered_error
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T22:57:06.577095+00:00
-- url     : https://prove2.me/submissions/b15c21ee-10e5-4c62-a203-15e142e92bac

-- Generated proof for MIPStarRE.QPBT.ExtendedLineGame.scalarNonlinearMass_le_ordered_error.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_f5.hex_c1.Def_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_c3.hex_a7.Def_QPBT_QPBT_Algebra_LowDegreeCode
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_15.hex_e3.Def_QPBT_QPBT_Combining_DirectLowDegree_Game
import Definitions.hex_b9.hex_d1.Def_QPBT_QPBT_Combining_DirectLowDegree_Geometry
import Definitions.hex_b4.hex_73.Def_QPBT_QPBT_Combining_ExtendedLineGame_RoundedPolynomialEstimates
import Definitions.hex_1a.hex_d0.Def_QPBT_QPBT_Combining_ExtendedLineGame_ScalarNonlinearMass
import Definitions.hex_1c.hex_27.Def_QPBT_QPBT_Combining_ExtendedLineGame_ScalarPolynomial
import Definitions.hex_49.hex_85.Def_QPBT_QPBT_Combining_Points
import Definitions.hex_6f.hex_48.Def_QPBT_QPBT_Combining_Points_PlacementSupport
import Definitions.hex_57.hex_76.Def_QPBT_QPBT_Combining_PolynomialImageBounds
import Definitions.hex_1c.hex_af.Def_QPBT_QPBT_Combining_Witnesses
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_85.hex_5d.Def_QPBT_QPBT_Games_DistanceTheorems_Support
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_73.hex_75.Def_QPBT_QPBT_Observables_ExpandedDefs
import Definitions.hex_76.hex_b1.Def_QPBT_QPBT_Observables_PointConsistency
import Definitions.hex_c6.hex_cd.Def_QPBT_QPBT_State
import Definitions.hex_a7.hex_e7.Def_QPBT_QPBT_Test_LowDegreeGameMeasurements
import Definitions.hex_b8.hex_fa.Def_QPBT_QPBT_Test_MagicSquareTheorems_Rigidity_GroundSlice
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_59.hex_5f.Thm_MIPStarRE_QPBT_ExtendedLineGame_scalarPolynomial_eval
import Theorems.hex_19.hex_a6.Thm_MIPStarRE_QPBT_PolynomialImageBounds_nonlinear_mass_le_ordered_error
import Theorems.hex_3c.hex_11.Thm_MIPStarRE_QPBT_ProjectiveSetting_place_comm
import Theorems.hex_9a.hex_ec.Thm_MIPStarRE_QPBT_ProjectiveSetting_place_conjTranspose
import Theorems.hex_4c.hex_ca.Thm_MIPStarRE_QPBT_ProjectiveSetting_place_mul

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.LDT.MakingMeasurementsProjective
end LIDT.MIPStarRE.LDT.MakingMeasurementsProjective
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.DistanceCalculus
end MIPStarRE.QPBT.DistanceCalculus
namespace MIPStarRE.QPBT.ExtendedLineGame
end MIPStarRE.QPBT.ExtendedLineGame
namespace MIPStarRE.QPBT.PolynomialImageBounds
end MIPStarRE.QPBT.PolynomialImageBounds
namespace MIPStarRE.QPBT.ProjectiveSetting
end MIPStarRE.QPBT.ProjectiveSetting

/- Source helpers from QPBT/Combining/ExtendedLineGame/ScalarNonlinearMass.lean. -/
/-!
# Scalar-nonlinear mass of the actual rounded measurements

The full polynomial-outcome ordered estimate is composed with the concentration
bound for scalar-nonlinear outcomes. Opposite placements commute; no symmetry of the
player spaces is required. Projectivity retains the actual outcome masses.

## References

`eq:qld-g-42`, `eq:qld-g-prime`, and `eq:qld-g-prime-bound`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1283-1326`.
This is only scalar-linearity concentration; the variable-separation estimates
and retained overlaps are separate results.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum DistanceCalculus PolynomialImageBounds

noncomputable section

namespace ExtendedLineGame



private theorem placed_orderedIndicator {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (p : _root_.MIPStarRE.QPBT.Placement) (x : _root_.MIPStarRE.QPBT.ExtendedPointQuestion P)
    (a : _root_.MIPStarRE.QPBT.PauliScalar P) :
    _root_.MIPStarRE.QPBT.PolynomialImageBounds.orderedIndicator (S.placedMeasurement p (S.pointMeasExp p.side .X x.1.1))
      (S.placedMeasurement p (S.pointMeasExp p.side .Z x.1.2)) x.2.1 x.2.2 a =
    S.place p (∑ ab ∈ Finset.univ.filter (fun ab : _root_.MIPStarRE.QPBT.PauliScalar P × _root_.MIPStarRE.QPBT.PauliScalar P =>
        x.2.1 * ab.1 + x.2.2 * ab.2 = a),
      (S.pointMeasExp p.side .X x.1.1).effect ab.1 *
        (S.pointMeasExp p.side .Z x.1.2).effect ab.2) := by
  rw [S.place_finsetSum, Finset.sum_filter]
  simp only [_root_.MIPStarRE.QPBT.PolynomialImageBounds.orderedIndicator, _root_.MIPStarRE.QPBT.ProjectiveSetting.placedMeasurement_effect,
    _root_.MIPStarRE.QPBT.ProjectiveSetting.place_mul]

/-- Opposite placements commute, identifying the residual on the actual
projected state with the ordered-error residual. This supports both orders
of `eq:qld-g-42/43` and blueprint `lem:qld-4-7`. -/
theorem placed_residual {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (p1 p2 : _root_.MIPStarRE.QPBT.Placement) (hopposite : p1.IsOpposite p2)
    (R : _root_.LIDT.MIPStarRE.Quantum.Op (S.ExpandedLocalSpace p1.side)) (T : _root_.LIDT.MIPStarRE.Quantum.Op (S.ExpandedLocalSpace p2.side)) :
    _root_.MIPStarRE.QPBT.applyOperatorToState (S.place p1 R) S.psiHat -
      _root_.MIPStarRE.QPBT.applyOperatorToState (S.place p2 T)
        (_root_.MIPStarRE.QPBT.applyOperatorToState (S.place p1 R) S.psiHat) =
      _root_.MIPStarRE.QPBT.applyOperatorToState (S.place p1 R * (1 - S.place p2 T)) S.psiHat := by
  rw [← _root_.MIPStarRE.QPBT.DistanceCalculus.applyOperatorToState_mul, ← S.place_comm p1 p2 hopposite R T, mul_sub, mul_one]
  simp only [_root_.MIPStarRE.QPBT.applyOperatorToState, map_sub, LinearMap.sub_apply]












end ExtendedLineGame

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Combining/ExtendedLineGame/ScalarPolynomial.lean. -/
/-!
# Scalar and base coefficients of the rounded polynomial outcomes

The singleton polynomial is transported through the canonical field equivalence
and Mathlib's equivalence between a polynomial in a sum of variables and an
iterated polynomial ring. Its individual-degree certificate controls both levels.
Splitting each base coefficient by either block gives the partial degrees used
in the fiber calculation. Independence of both wrong blocks identifies the
outcome with the existing bounded polynomial-pair combining map.

## References

`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1310-1326`,
the coefficient expansion preceding `eq:qld-g-prime-bound`.
The partial coefficient argument and separated image are at lines 1341--1368,
`eq:qld-g-2` and `eq:qld-g-non-separable`; blueprint `lem:qld-4-7`.
-/

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement

noncomputable section

namespace ExtendedLineGame

private theorem coeff_coeff_sumRingEquiv {F A B : Type*} [CommSemiring F]
    (p : MvPolynomial (A ⊕ B) F) (a : A →₀ ℕ) (b : B →₀ ℕ) :
    ((MvPolynomial.sumRingEquiv F A B p).coeff a).coeff b =
      p.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [MvPolynomial.sumRingEquiv, MvPolynomial.coeff,
    AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]

private theorem totalDegree_le_of_exponents {F : Type*} [CommSemiring F]
    {n d : ℕ} (p : MvPolynomial (Fin n) F)
    (h : ∀ e ∈ p.support, ∀ i, e i ≤ d) : p.totalDegree ≤ n * d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro e he
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    ∑ i : Fin n, e i ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => h e he i
    _ = n * d := by simp

private theorem sumRingEquiv_degrees {F : Type*} [CommSemiring F] {k n d : ℕ}
    (p : MvPolynomial (Fin k ⊕ Fin n) F)
    (h : ∀ e ∈ p.support, ∀ i, e i ≤ d) :
    (∀ a, ((MvPolynomial.sumRingEquiv F (Fin k) (Fin n) p).coeff a).totalDegree ≤
      n * d) ∧ (MvPolynomial.sumRingEquiv F (Fin k) (Fin n) p).totalDegree ≤ k * d := by
  have hc (a : Fin k →₀ ℕ) (b : Fin n →₀ ℕ)
      (hb : b ∈ ((MvPolynomial.sumRingEquiv F (Fin k) (Fin n) p).coeff a).support) :
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ p.support := by
    simpa only [MvPolynomial.mem_support_iff, coeff_coeff_sumRingEquiv] using hb
  constructor
  · intro a
    apply totalDegree_le_of_exponents
    intro b hb i
    simpa using h _ (hc a b hb) (Sum.inr i)
  · apply totalDegree_le_of_exponents
    intro a ha i
    obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.mpr
      (MvPolynomial.mem_support_iff.mp ha)
    simpa using h _ (hc a b hb) (Sum.inl i)







private theorem scalarPolynomial_renamed_exponents (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (g : _root_.MIPStarRE.QPBT.DirectPolyTuple P.extendedDirectLd) :
    ∀ e ∈ (MvPolynomial.rename (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseCoordinateEquiv P.m)
      (MvPolynomial.map (_root_.MIPStarRE.QPBT.extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1)).support,
      ∀ i, e i ≤ P.d := by
  intro e he i
  obtain ⟨v, hv, hvp⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _
    (MvPolynomial.mem_support_iff.mp he)
  have hmem := MvPolynomial.support_map_subset _ _ (MvPolynomial.mem_support_iff.mpr hvp)
  have hdeg := _root_.LIDT.MIPStarRE.LDT.Preliminaries.degreeOf_le_of_mem_polyFunc (g (0 : Fin 1)).2
    ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseCoordinateEquiv P.m).symm i)
  have hvbound := (MvPolynomial.le_degreeOf_of_mem_support _ hmem).trans hdeg
  change v ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseCoordinateEquiv P.m).symm i) ≤ P.d at hvbound
  subst e
  simpa only [Finsupp.mapDomain_equiv_apply] using hvbound

/-- Both degree bounds follow from the genuine individual-degree certificate:
every base coefficient has degree at most `2md`, and the outer scalar
polynomial has degree at most `2d`. No degree hypothesis is added. -/
theorem scalarPolynomial_degrees (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (g : _root_.MIPStarRE.QPBT.DirectPolyTuple P.extendedDirectLd) :
    (∀ a, ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).coeff a).totalDegree ≤ 2 * P.m * P.d) ∧
      (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).totalDegree ≤ 2 * P.d := by
  exact sumRingEquiv_degrees _ (scalarPolynomial_renamed_exponents P g)









/-- The combined degree term in the concentration estimate. -/
theorem scalarPolynomial_degree_term_le (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (g : _root_.MIPStarRE.QPBT.DirectPolyTuple P.extendedDirectLd) :
    ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).support.sup fun e =>
      ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).coeff e).totalDegree) +
        max 1 (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).totalDegree + 1 ≤ (2 * P.m + 2) * P.d + 1 := by
  have h := _root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial_degrees P g
  have hc : ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).support.sup fun e =>
      ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).coeff e).totalDegree) ≤ 2 * P.m * P.d :=
    Finset.sup_le fun e _ => h.1 e
  have ho : max 1 (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).totalDegree ≤ 2 * P.d :=
    max_le (by have := P.hd; omega) h.2
  calc
    _ ≤ 2 * P.m * P.d + 2 * P.d + 1 := Nat.add_le_add_right (Nat.add_le_add hc ho) 1
    _ = _ := by ring























end ExtendedLineGame

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Combining/Points/PlacementSupport.lean. -/
/-!
# Placement calculus on the expanded state

This module records the algebra of the four register placements used by the
combining argument: a placement is a unital `*`-homomorphism, placements on
opposite register pairs commute, and the crosswise exchange of the two EPR
pairs of the expanded state carries the placement `AA'` to `AB''` and `BA''`
to `BB'` while fixing the expanded state.  The last fact transfers every
state-dependent distance between the two bipartition schemes of
`def:symmetric-equivalents` without assuming a symmetric strategy.

## References

The placements are those of `def:symmetric-equivalents`, blueprint
`blueprint/src/chapter/ch14_qpbt_observables.tex`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:420-450`.  The
placement module proves EPR-exchange invariance for the involution
`(A' B'')(A'' B')`, which fixes `A` and `B`, in
`ProjectiveSetting.reindexState_eprCrossSwap_psiHat`; its use for
`lem:qld-4-10` is analyzed in
`docs/paper-gaps/qpbt_linearity-theorem-quotation.tex`.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace ProjectiveSetting

variable {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}

/-! ## Placements as reindexed tensor factors -/













/-! ## The placement is a unital `*`-homomorphism -/





















/-- A placed projective measurement is projective. -/
theorem placedMeasurement_isProjective (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε)
    (p : _root_.MIPStarRE.QPBT.Placement) {α : Type*} [Fintype α]
    (M : _root_.LIDT.MIPStarRE.Quantum.Measurement α (S.ExpandedLocalSpace p.side))
    (hM : _root_.MIPStarRE.QPBT.Measurement.IsProjective M) :
    _root_.MIPStarRE.QPBT.Measurement.IsProjective (S.placedMeasurement p M) := by
  intro a
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · change S.place p (M.effect a) * S.place p (M.effect a) =
      S.place p (M.effect a)
    rw [← _root_.MIPStarRE.QPBT.ProjectiveSetting.place_mul, (hM a).isIdempotentElem.eq]
  · change star (S.place p (M.effect a)) = S.place p (M.effect a)
    rw [Matrix.star_eq_conjTranspose, ← _root_.MIPStarRE.QPBT.ProjectiveSetting.place_conjTranspose,
      (hM a).isSelfAdjoint.isHermitian.eq]

end ProjectiveSetting

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Games/DistanceTheorems/Support.lean. -/
/-!
# Finite-dimensional operator estimates for state-dependent distance

This module contains finite-dimensional operator and finite-sum identities used
by the paper-facing distance theorems. It introduces no new mathematical
assumptions or source-facing statements.

## References

- `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:295-395`
- `references/ldt-paper/preliminaries.tex:649-666`
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT.DistanceCalculus

open LIDT.MIPStarRE.LDT LIDT.MIPStarRE.Quantum
open LIDT.MIPStarRE.LDT.MakingMeasurementsProjective



























/-- The state quadratic form is additive over finite sums of operators. This is
the formalization-only identity `lem:distance-qform-finset-sum`, used to expand
the relabeled overlaps in `lem:ld-sandwich`; detailed source proof
`references/neexp-paper/05_quantum_preliminaries.tex:952-999`. -/
theorem stateQForm_finset_sum {β ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (s : Finset β) (M : β → _root_.LIDT.MIPStarRE.Quantum.Op ι) :
    _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm ψ (∑ b ∈ s, M b) = ∑ b ∈ s, _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm ψ (M b) := by
  simp [_root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm, _root_.MIPStarRE.QPBT.applyOperatorToState]









/-- The quadratic form of the identity is the squared vector norm. -/
theorem stateQForm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm ψ (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι) = ‖ψ‖ ^ 2 := by
  have hone : _root_.MIPStarRE.QPBT.applyOperatorToState (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι) ψ = ψ := by
    simp [_root_.MIPStarRE.QPBT.applyOperatorToState]
  rw [_root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm, hone]
  simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)





















































end MIPStarRE.QPBT.DistanceCalculus

/- Source helpers from QPBT/Observables/ExpandedPlacement.lean. -/
/-!
# Placing operators on the expanded state

The four register placements of `def:symmetric-equivalents` put an operator of
one player's expanded local space on one of the register pairs `AA'`, `BA''`,
`BB'` and `AB''` of the expanded state `psiHat`.  This module records how such
a placement acts on `psiHat`: after the shuffle of `eq:def-psihat` the placed
operator is a threefold tensor product, so a factorized operator whose Pauli
factor is an isometry has the same state-dependent norm as its strategy factor
placed on the original state.  No symmetry between the two players is used;
each of the four placements is treated explicitly.

## References

The declarations support `def:symmetric-equivalents` and `lem:qld-comm-cons`
in `blueprint/src/chapter/ch14_qpbt_observables.tex:1002-1031` and
`blueprint/src/chapter/ch14_qpbt_observables.tex:1139-1178`.  Their paper source
is `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:420-505`.
-/

@[expose] public section

-- The unshuffled six-register index type of `eq:def-psihat` is a fourfold
-- iterated product; instance search for its `Fintype` and `DecidableEq`
-- structure needs a larger budget than the default.
set_option synthInstance.maxSize 400

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

/-! ## Coordinate tensors -/











namespace ProjectiveSetting





variable {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}

/-! ## The strategy factor of a placement -/





/-! ## The action of a placement on the expanded state -/

/-- The expanded state is the shuffle of the coordinate tensor of the strategy
state with the two EPR ancillas. This is `eq:def-psihat`, paper
`14_analysis_of_the_pauli_basis_test.tex:367-372`, blueprint
`ch14_qpbt_observables.tex:895-918`. -/
theorem psiHat_eq_reindexState (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) :
    S.psiHat = _root_.MIPStarRE.QPBT.reindexState (_root_.MIPStarRE.QPBT.sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
      (_root_.MIPStarRE.QPBT.vecTensor (_root_.MIPStarRE.QPBT.vecTensor S.toStrategy.ψ (_root_.MIPStarRE.QPBT.eprState (_root_.MIPStarRE.QPBT.PauliRegister P)))
        (_root_.MIPStarRE.QPBT.eprState (_root_.MIPStarRE.QPBT.PauliRegister P))) := rfl

/-- The expanded strategy state is normalized. -/
theorem psiHat_norm (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) : ‖S.psiHat‖ = 1 := by
  rw [_root_.MIPStarRE.QPBT.ProjectiveSetting.psiHat_eq_reindexState, _root_.MIPStarRE.QPBT.reindexState_norm_eq, _root_.MIPStarRE.QPBT.vecTensor_norm_eq,
    _root_.MIPStarRE.QPBT.vecTensor_norm_eq, S.toStrategy.ψ_norm, _root_.MIPStarRE.QPBT.eprState_norm]
  norm_num

/-! ## Opposite-placement bipartitions -/













/-! ## The four placements -/



























end ProjectiveSetting

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Combining/PolynomialImageBounds.lean. -/
/-!
# Indicator-weighted ordered products

This module proves the local norm calculation in `eq:qld-g-prime`. The state
vector is not assumed normalized: its squared norm controls the exceptional
coefficient, so the estimate can be summed over all polynomial outcomes.
The measurements act on an arbitrary finite space, which includes either
player's placed expanded measurements.

The coefficient-polynomial argument also bounds mass outside the scalar-linear
image, with its actual ordered-correlation error displayed in the conclusion.
These are auxiliary estimates, not the global polynomial-pair construction.
The remaining block-separation and construction obligations are recorded in
`docs/paper-gaps/qpbt_combined-lines-error-term.tex` and issue Dengnifer/MIPStarRE-QPBT-bak#513.

Only the dependency chain needed for these estimates is exposed; supporting
lemmas remain private.

## References

* `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1289-1326`,
  especially `eq:qld-g-42`, `eq:qld-g-43`, and `eq:qld-g-prime`.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum DistanceCalculus

noncomputable section

namespace PolynomialImageBounds

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]





















/-- Completeness and projectivity preserve total squared state mass. This is
the normalization used after summing `eq:qld-g-prime` over polynomial labels. -/
theorem sum_projective_state_norm_sq {Γ : Type*} [Fintype Γ]
    (S : _root_.LIDT.MIPStarRE.Quantum.Measurement Γ ι) (hS : _root_.MIPStarRE.QPBT.Measurement.IsProjective S)
    (ψ : EuclideanSpace ℂ ι) :
    ∑ g : Γ, ‖_root_.MIPStarRE.QPBT.applyOperatorToState (S.effect g) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [_root_.MIPStarRE.QPBT.MagicSquareRigidity.norm_applyOperatorToState_sq, _root_.MIPStarRE.QPBT.DistanceCalculus.measurement_effect_hermitian,
    fun g => (hS g).isIdempotentElem.eq]
  change (∑ g : Γ, _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm ψ (S.effect g)) = ‖ψ‖ ^ 2
  rw [← _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm_finset_sum, S.sum_eq_one, _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm_one]

























end PolynomialImageBounds

end

end MIPStarRE.QPBT

/-!
# Scalar-nonlinear mass of the actual rounded measurements

The full polynomial-outcome ordered estimate is composed with the concentration
bound for scalar-nonlinear outcomes. Opposite placements commute; no symmetry of the
player spaces is required. Projectivity retains the actual outcome masses.

## References

`eq:qld-g-42`, `eq:qld-g-prime`, and `eq:qld-g-prime-bound`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1283-1326`.
This is only scalar-linearity concentration; the variable-separation estimates
and retained overlaps are separate results.
-/



open scoped BigOperators Matrix MatrixOrder ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum MIPStarRE.QPBT.DistanceCalculus MIPStarRE.QPBT.PolynomialImageBounds



open MIPStarRE.QPBT.ExtendedLineGame

theorem solution {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (p1 p2 : _root_.MIPStarRE.QPBT.Placement) (hopposite : p1.IsOpposite p2)
    (R : _root_.MIPStarRE.QPBT.DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p1.side))
    (hR : _root_.MIPStarRE.QPBT.Measurement.IsProjective R) :
    _root_.MIPStarRE.QPBT.ExtendedLineGame.scalarNonlinearMass S p1 R ≤ 2 * _root_.MIPStarRE.QPBT.ExtendedLineGame.extendedPolynomialOrderedError S p1 p2 R false +
      2 * (((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q := by
  classical
  let s := Finset.univ.filter (fun g => ¬ ∃ r t : MvPolynomial (Fin (2 * P.m))
      (_root_.MIPStarRE.QPBT.PauliScalar P), _root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g =
        MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1)
  let ψ := fun g => _root_.MIPStarRE.QPBT.applyOperatorToState (S.place p1 (R.effect g)) S.psiHat
  let X := fun u : Fin (2 * P.m) → _root_.MIPStarRE.QPBT.PauliScalar P => S.placedMeasurement p2
    (S.pointMeasExp p2.side .X (fun i => u ((_root_.MIPStarRE.QPBT.ExtendedLineGame.baseCoordinateEquiv P.m).symm (.inl i))))
  let Z := fun u : Fin (2 * P.m) → _root_.MIPStarRE.QPBT.PauliScalar P => S.placedMeasurement p2
    (S.pointMeasExp p2.side .Z (fun i => u ((_root_.MIPStarRE.QPBT.ExtendedLineGame.baseCoordinateEquiv P.m).symm (.inr i))))
  have hX : ∀ u, _root_.MIPStarRE.QPBT.Measurement.IsProjective (X u) := fun u =>
    S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _)
  have hZ : ∀ u, _root_.MIPStarRE.QPBT.Measurement.IsProjective (Z u) := fun u =>
    S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _)
  have h := _root_.MIPStarRE.QPBT.PolynomialImageBounds.nonlinear_mass_le_ordered_error s (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P)
    (fun g hg => (Finset.mem_filter.mp hg).2) X Z hX hZ ψ
  have hmass : ∑ g, ‖ψ g‖ ^ 2 = 1 := by
    simpa only [ψ, _root_.MIPStarRE.QPBT.ProjectiveSetting.placedMeasurement_effect, S.psiHat_norm, one_pow] using
      _root_.MIPStarRE.QPBT.PolynomialImageBounds.sum_projective_state_norm_sq (S.placedMeasurement p1 R)
        (S.placedMeasurement_isProjective p1 R hR) S.psiHat
  have hdegree : (∑ g ∈ s,
      (((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).support.sup fun e =>
          ((_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).coeff e).totalDegree) +
        max 1 (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g).totalDegree + 1 : ℕ) /
          (Fintype.card (_root_.MIPStarRE.QPBT.PauliScalar P) : ℝ) * ‖ψ g‖ ^ 2) ≤
      (((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q := by
    have hcard : Fintype.card (_root_.MIPStarRE.QPBT.PauliScalar P) = P.q :=
      @_root_.LIDT.MIPStarRE.LDT.FieldModel.card P.q P.model.toFieldModel
    rw [hcard]
    calc
      _ ≤ ∑ g ∈ s, ((((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q) * ‖ψ g‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro g _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast _root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial_degree_term_le P g
      _ ≤ ∑ g, ((((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q) * ‖ψ g‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
          intros; positivity)
      _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  let f := fun (u : Fin (2 * P.m) → _root_.MIPStarRE.QPBT.PauliScalar P) (v : Fin 2 → _root_.MIPStarRE.QPBT.PauliScalar P) g =>
    ‖ψ g - _root_.MIPStarRE.QPBT.applyOperatorToState (_root_.MIPStarRE.QPBT.PolynomialImageBounds.orderedIndicator (X u) (Z u) (v 0) (v 1)
      (MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u)
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial P g)))) (ψ g)‖ ^ 2
  have hfull : _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Fin (2 * P.m) → _root_.MIPStarRE.QPBT.PauliScalar P)) (fun u =>
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Fin 2 → _root_.MIPStarRE.QPBT.PauliScalar P)) (fun v => ∑ g, f u v g)) =
        _root_.MIPStarRE.QPBT.ExtendedLineGame.extendedPolynomialOrderedError S p1 p2 R false := by
    rw [← _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_prod (fun u v => ∑ g, f u v g)]
    unfold _root_.MIPStarRE.QPBT.ExtendedLineGame.extendedPolynomialOrderedError
    rw [_root_.LIDT.MIPStarRE.LDT.avgOver_uniform_equiv (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P).symm]
    apply _root_.LIDT.MIPStarRE.LDT.avgOver_congr
    rintro ⟨u, v⟩
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [f]
    rw [_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarPolynomial_eval]
    have hXZ : _root_.MIPStarRE.QPBT.PolynomialImageBounds.orderedIndicator (X u) (Z u) (v 0) (v 1)
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.extendedPolynomialRead P (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P (u, v)) g) =
        _root_.MIPStarRE.QPBT.PolynomialImageBounds.orderedIndicator
          (S.placedMeasurement p2 (S.pointMeasExp p2.side .X
            (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P (u, v)).1.1))
          (S.placedMeasurement p2 (S.pointMeasExp p2.side .Z
            (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P (u, v)).1.2))
          (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P (u, v)).2.1
          (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P (u, v)).2.2
          (_root_.MIPStarRE.QPBT.ExtendedLineGame.extendedPolynomialRead P (_root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv P (u, v)) g) := by
      simp [X, Z, _root_.MIPStarRE.QPBT.ExtendedLineGame.scalarBaseQuestionEquiv, Equiv.piCongrLeft_apply]
    rw [hXZ, placed_orderedIndicator]
    dsimp only [ψ]
    rw [_root_.MIPStarRE.QPBT.ExtendedLineGame.placed_residual S p1 p2 hopposite]
    rfl
  have herror : _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Fin (2 * P.m) → _root_.MIPStarRE.QPBT.PauliScalar P)) (fun u =>
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Fin 2 → _root_.MIPStarRE.QPBT.PauliScalar P)) (fun v => ∑ g ∈ s, f u v g)) ≤
        _root_.MIPStarRE.QPBT.ExtendedLineGame.extendedPolynomialOrderedError S p1 p2 R false := by
    rw [← hfull]
    apply _root_.LIDT.MIPStarRE.LDT.avgOver_mono
    intro u
    apply _root_.LIDT.MIPStarRE.LDT.avgOver_mono
    intro v
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intros; exact sq_nonneg _)
  change _root_.MIPStarRE.QPBT.ExtendedLineGame.scalarNonlinearMass S p1 R ≤ 2 * _ + 2 * _ at h
  have hout := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left herror (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hdegree (by norm_num : (0 : ℝ) ≤ 2)))
  simpa only [mul_div_assoc] using hout
