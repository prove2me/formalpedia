-- Prove2me | Definitions.hex_22.hex_c6.Def_NCTBatch043
-- name    : NCTBatch043
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:12:29.688852+00:00
-- url     : https://prove2.me/theorems/22c6eeca-9a8f-5bc6-9da1-ac9413084435
-- title:
--   Quantum soundness of the low individual degree game
-- statement:
--   Field coordinates, polynomial answers, projective measurements and bipartite strategies identify the finite game with the low individual degree test. For a strategy of success at least $1-\varepsilon$, the test supplies two projective measurements on polynomials with controlled consistency errors. The sampling parameter is positive and at least $400md$, where $m$ is the number of variables and $d$ is the individual degree.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/LIDT/Bridge/Main.lean
--   Companion modules in the same revision include MIPRE.Background.LIDT.Bridge.Defect, MIPRE.Background.LIDT.Bridge.Field, MIPRE.Background.LIDT.Bridge.Polynomial, MIPRE.Background.LIDT.Bridge.Measurement, MIPRE.Background.LIDT.Bridge.Strategy.
--   Field and measurement adapters include lemmas by Sirui Lu and MIPStarRE contributors (Apache-2.0), adapted from https://prove2.me/theorems/3d530457-fd86-423c-b753-c0c27b32319b.

import Definitions.hex_61.hex_cb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_5c.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_89.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_98.hex_93.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_a4.hex_ae.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_d5.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_9e.hex_70.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_8c.hex_40.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_db.hex_56.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_53.hex_87.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_f1.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_6a.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_6b.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_ed.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_21.hex_0c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_ScalarBounds_Definitions
import Definitions.hex_29.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProj_DirectSum
import Definitions.hex_31.hex_27.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProj_Measurements
import Definitions.hex_5a.hex_c7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_db.hex_e8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_43.hex_65.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_6d.hex_44.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_eb.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_b9.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Theorems.hex_0f.hex_76.Thm_MIPStarRE_LDT_SubMeas_postprocess_comp
import Theorems.hex_26.hex_f2.Thm_MIPStarRE_LDT_Test_mainFormalConclusion_ofRoleRegisterScalarBoundary
import Theorems.hex_60.hex_92.Thm_MIPStarRE_LDT_avgOver_mono
import Theorems.hex_93.hex_2f.Thm_MIPStarRE_LDT_ev_finset_sum
import Theorems.hex_09.hex_bb.Thm_MIPStarRE_LDT_ev_sum
import Theorems.hex_54.hex_f0.Thm_MIPStarRE_LDT_opTensor_sum_left_finset
import Theorems.hex_82.hex_9f.Thm_MIPStarRE_LDT_opTensor_sum_left_univ
import Theorems.hex_6c.hex_f8.Thm_MIPStarRE_LDT_opTensor_sum_right_finset
import Theorems.hex_9a.hex_47.Thm_MIPStarRE_LDT_opTensor_sum_right_univ
import Theorems.hex_dc.hex_ca.Thm_MIPStarRE_LDT_qBipartiteConsDefect_le_one_of_isNormalized
import Theorems.hex_71.hex_15.Thm_MIPStarRE_Quantum_normalizedTrace_mul_comm
import Theorems.hex_3c.hex_e9.Thm_MIPStarRE_Quantum_normalizedTrace_smul
import Theorems.hex_9b.hex_ba.Thm_MIPStarRE_LDT_PureState_toQuantumState_isNormalized
import Theorems.hex_a6.hex_7d.Thm_MIPStarRE_LDT_ProjMeas_outcome_hermitian
import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_fc.hex_fb.Def_NCTBatch037
import Definitions.hex_94.hex_aa.Def_NCTSof01

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/Basic/QuantumState.lean
-/
/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/Basic/DistributionAvg.lean
-/
/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/Test/Defs.lean
-/
/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/Test/MainTheorem/MainFormal.lean
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/LIDT/Bridge/Main.lean (solution of MIPRE.LIDT.Bridge.soundness);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

attribute [simp] MIPStarRE.LDT.SubMeas.postprocess_comp

namespace MIPStarRE.LDT.PureState
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
theorem normalizedTrace_density_mul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ψ : PureState ι) (X : MIPStarRE.Quantum.Op ι) :
    MIPStarRE.Quantum.normalizedTrace ((ψ : QuantumState ι).density * X) =
      star ψ.vector ⬝ᵥ (X *ᵥ ψ.vector) := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    MIPStarRE.Quantum.normalizedTrace ((ψ : QuantumState ι).density * X)
      = MIPStarRE.Quantum.normalizedTrace (X * (ψ : QuantumState ι).density) := by
          rw [MIPStarRE.Quantum.normalizedTrace_mul_comm]
    _ = MIPStarRE.Quantum.normalizedTrace (X * ψ.density) := by rfl
    _ = MIPStarRE.Quantum.normalizedTrace
          ((Fintype.card ι : ℂ) • (X * Matrix.vecMulVec ψ.vector (star ψ.vector))) := by
          simp [density, pureDensity]
    _ = (Fintype.card ι : ℂ) *
          MIPStarRE.Quantum.normalizedTrace (X * Matrix.vecMulVec ψ.vector (star ψ.vector)) := by
          rw [MIPStarRE.Quantum.normalizedTrace_smul]
    _ = (Fintype.card ι : ℂ) *
          (((X * Matrix.vecMulVec ψ.vector (star ψ.vector)).trace) /
            (Fintype.card ι : ℂ)) := by
          simp [MIPStarRE.Quantum.normalizedTrace]
    _ = (Fintype.card ι : ℂ) *
          (((Matrix.vecMulVec (X *ᵥ ψ.vector) (star ψ.vector)).trace) /
            (Fintype.card ι : ℂ)) := by
          rw [Matrix.mul_vecMulVec]
    _ = (Fintype.card ι : ℂ) *
          (((X *ᵥ ψ.vector) ⬝ᵥ star ψ.vector) / (Fintype.card ι : ℂ)) := by
          rw [Matrix.trace_vecMulVec]
    _ = (X *ᵥ ψ.vector) ⬝ᵥ star ψ.vector := by
          field_simp [hcard]
    _ = star ψ.vector ⬝ᵥ (X *ᵥ ψ.vector) := by
          rw [dotProduct_comm]
end
end MIPStarRE.LDT.PureState

namespace MIPStarRE.LDT
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
theorem PureState.ev_eq_re_inner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ψ : PureState ι) (X : MIPStarRE.Quantum.Op ι) :
    ev (ψ : QuantumState ι) X =
      Complex.re (star ψ.vector ⬝ᵥ (X *ᵥ ψ.vector)) := by
  unfold ev
  rw [ψ.normalizedTrace_density_mul]
end
end MIPStarRE.LDT

namespace MIPStarRE.LDT
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/-- The average of a constant scalar is the total mass times that scalar. -/
theorem avgOver_const {α : Type*} (𝒟 : Distribution α) (c : Error) :
    avgOver 𝒟 (fun _ : α => c) =
      (∑ a ∈ 𝒟.support, 𝒟.weight a) * c := by
  unfold avgOver
  rw [Finset.sum_mul]
end
end MIPStarRE.LDT

namespace MIPStarRE.LDT
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/-- Averaging a constant against a probability distribution returns that constant. -/
theorem avgOver_const_of_isProbability {α : Type*} (𝒟 : Distribution α)
    (h𝒟 : 𝒟.IsProbability) (c : Error) :
    avgOver 𝒟 (fun _ : α => c) = c := by
  rw [avgOver_const, h𝒟.weight_sum_eq_one, one_mul]
end
end MIPStarRE.LDT

namespace MIPStarRE.LDT
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/-- Under a probability question distribution, the averaged bipartite consistency
error is bounded by `1`. -/
theorem bipartiteConsError_le_one_of_isProbability {Question Outcome : Type*}
    {ιA ιB : Type*} [Fintype Outcome] [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB]
    (ψ : QuantumState (ιA × ιB)) (hψ : ψ.IsNormalized)
    (𝒟 : Distribution Question) (h𝒟 : 𝒟.IsProbability)
    (A : IdxSubMeas Question Outcome ιA) (B : IdxSubMeas Question Outcome ιB) :
    bipartiteConsError ψ 𝒟 A B ≤ 1 := by
  unfold bipartiteConsError
  calc
    avgOver 𝒟 (fun q => qBipartiteConsDefect ψ (A q) (B q))
      ≤ avgOver 𝒟 (fun _ : Question => 1) := by
          refine avgOver_mono _ _ _ ?_
          intro q
          exact qBipartiteConsDefect_le_one_of_isNormalized ψ hψ (A q) (B q)
    _ = 1 := avgOver_const_of_isProbability 𝒟 h𝒟 1
end
end MIPStarRE.LDT

namespace MIPStarRE.LDT
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/-- Under the uniform question distribution, the averaged bipartite consistency
error is bounded by `1`. -/
theorem bipartiteConsError_uniform_le_one {Question Outcome : Type*}
    {ιA ιB : Type*} [Fintype Question] [DecidableEq Question] [Nonempty Question]
    [Fintype Outcome] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : QuantumState (ιA × ιB)) (hψ : ψ.IsNormalized)
    (A : IdxSubMeas Question Outcome ιA) (B : IdxSubMeas Question Outcome ιB) :
    bipartiteConsError ψ (uniformDistribution Question) A B ≤ 1 := by
  exact bipartiteConsError_le_one_of_isProbability ψ hψ
    (uniformDistribution Question) (uniformDistribution_isProbability Question) A B
end
end MIPStarRE.LDT

namespace MIPStarRE.LDT.Test
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/--
Trivial saturated-error branch for the printed two-space theorem
`thm:main-formal`.

Paper origin: `references/ldt-paper/test_definition.tex:180-202`.

**Source:** This is a source-faithful saturated-error branch: when the printed
target error is at least `1`, the consistency conclusion follows from the
normalization bound for bipartite consistency defects, without adding any
construction hypothesis to the source theorem.

Whenever `mainFormalError params k eps ≥ 1`, the three consistency conclusions
hold for arbitrary projective polynomial measurements, since each underlying
consistency defect is bounded by `1` for a normalized bipartite state and a
uniform question distribution.  The argument does not use the low individual
degree test hypothesis. -/
theorem mainFormal_trivial_witness
    (params : Parameters)
    [FieldModel params.q]
    {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    (strategy : ProjStrat params ιA ιB)
    (eps : Error)
    (k : ℕ)
    (herr : 1 ≤ mainFormalError params k eps) :
    ∃ G_A : ProjMeas (Polynomial params) ιA,
      ∃ G_B : ProjMeas (Polynomial params) ιB,
        ConsRel strategy.state (uniformDistribution (Point params))
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementA)
            (polynomialEvaluationFamily params G_B.toSubMeas)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution (Point params))
            (polynomialEvaluationFamily params G_A.toSubMeas)
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementB)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution Unit)
            (constSubMeasFamily G_A.toSubMeas)
            (constSubMeasFamily G_B.toSubMeas)
            (mainFormalError params k eps) := by
  classical
  haveI : Inhabited (Polynomial params) :=
    ⟨⟨0, by intro i; simp [MvPolynomial.degreeOf_zero]⟩⟩
  let trivialA : ProjMeas (Polynomial params) ιA :=
    ProjMeas.trivialDistinguishedOutcome (default : Polynomial params)
  let trivialB : ProjMeas (Polynomial params) ιB :=
    ProjMeas.trivialDistinguishedOutcome (default : Polynomial params)
  refine ⟨trivialA, trivialB, ?_, ?_, ?_⟩
  all_goals exact ⟨le_trans
    (bipartiteConsError_uniform_le_one strategy.state strategy.isNormalized _ _) herr⟩
end
end MIPStarRE.LDT.Test

namespace MIPStarRE.LDT.Test
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/--
Small-error branch for the corrected two-space theorem
`thm:main-formal`.

Paper origin: `references/ldt-paper/test_definition.tex:180-202`.

This theorem records the small-error branch of the corrected source theorem.
It is not an additional hypothesis of `thm:main-formal`; the source-boundary
reduction below calls it only after the saturated-error branch has been
discharged by `mainFormal_trivial_witness`.

The heterogeneous role-register symmetrization, factor-two
unsymmetrization, point-agreement branch, heterogeneous triangle step,
Schwartz--Zippel Step 5 calculation, the step making measurements projective,
completion, line-169 transport, final point-evaluation triangle, and scalar absorption into
`mainFormalError` are checked in the two-space route once the nonzero
scalar-cascade boundary `0 < k` is supplied.  This nonzero boundary is the
correction recorded in
`docs/paper-gaps/issue-422-main-formal-zero-k-boundary.tex`. -/
theorem mainFormal_smallErrorConclusion
    (params : Parameters)
    [FieldModel params.q]
    {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    (strategy : ProjStrat params ιA ιB)
    (eps : Error)
    (hpass : strategy.PassesLowIndividualDegreeTest eps)
    (k : ℕ)
    (hk : 400 * params.m * params.d ≤ k)
    (hk0 : 0 < k)
    (hsmall : ¬ 1 ≤ mainFormalError params k eps) :
    ∃ G_A : ProjMeas (Polynomial params) ιA,
      ∃ G_B : ProjMeas (Polynomial params) ιB,
        ConsRel strategy.state (uniformDistribution (Point params))
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementA)
            (polynomialEvaluationFamily params G_B.toSubMeas)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution (Point params))
            (polynomialEvaluationFamily params G_A.toSubMeas)
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementB)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution Unit)
            (constSubMeasFamily G_A.toSubMeas)
            (constSubMeasFamily G_B.toSubMeas)
            (mainFormalError params k eps) := by
  exact
    mainFormalConclusion_ofRoleRegisterScalarBoundary
      params strategy eps hpass k hk hk0 hsmall
end
end MIPStarRE.LDT.Test

namespace MIPStarRE.LDT.Test
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/--
Source-boundary reduction for the corrected two-space theorem
`thm:main-formal`.

Paper origin: `references/ldt-paper/test_definition.tex:180-202`.

This theorem closes the saturated-error branch of the source-boundary
argument.  If `mainFormalError params k eps ≥ 1`, the conclusion follows from
`mainFormal_trivial_witness`; otherwise the proof is exactly the named
small-error branch `mainFormal_smallErrorConclusion`.  This reduction
is not an additional hypothesis of `thm:main-formal`.
-/
theorem mainFormalConclusion
    (params : Parameters)
    [FieldModel params.q]
    {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    (strategy : ProjStrat params ιA ιB)
    (eps : Error)
    (hpass : strategy.PassesLowIndividualDegreeTest eps)
    (k : ℕ)
    (hk : 400 * params.m * params.d ≤ k)
    (hk0 : 0 < k) :
    ∃ G_A : ProjMeas (Polynomial params) ιA,
      ∃ G_B : ProjMeas (Polynomial params) ιB,
        ConsRel strategy.state (uniformDistribution (Point params))
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementA)
            (polynomialEvaluationFamily params G_B.toSubMeas)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution (Point params))
            (polynomialEvaluationFamily params G_A.toSubMeas)
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementB)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution Unit)
            (constSubMeasFamily G_A.toSubMeas)
            (constSubMeasFamily G_B.toSubMeas)
            (mainFormalError params k eps) := by
  by_cases hlarge : 1 ≤ mainFormalError params k eps
  · exact mainFormal_trivial_witness params strategy eps k hlarge
  · exact mainFormal_smallErrorConclusion params strategy eps hpass k hk hk0 hlarge
end
end MIPStarRE.LDT.Test

namespace MIPStarRE.LDT.Test
section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
/--
Corrected source statement of `thm:main-formal`.

Paper origin: `references/ldt-paper/test_definition.tex:180-202`.

This theorem records the two-space source theorem with the confirmed large-`k`
correction `k ≥ 400 m d`.  The paper prints the weaker hypothesis `k ≥ m d`;
the missing factor `400` is documented in
`docs/paper-gaps/issue-906-main-formal-k-bound.tex`.  The additional condition
`0 < k` corrects the zero-sampling boundary where the printed error collapses
to zero; this boundary is documented in
`docs/paper-gaps/issue-422-main-formal-zero-k-boundary.tex`. -/
theorem mainFormal
    (params : Parameters)
    [FieldModel params.q]
    {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    (strategy : ProjStrat params ιA ιB)
    (eps : Error)
    (hpass : strategy.lowIndividualDegreeFailureProbability ≤ eps)
    (k : ℕ)
    (hk : 400 * params.m * params.d ≤ k)
    (hk0 : 0 < k) :
    ∃ G_A : ProjMeas (Polynomial params) ιA,
      ∃ G_B : ProjMeas (Polynomial params) ιB,
        ConsRel strategy.state (uniformDistribution (Point params))
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementA)
            (polynomialEvaluationFamily params G_B.toSubMeas)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution (Point params))
            (polynomialEvaluationFamily params G_A.toSubMeas)
            (IdxProjMeas.toIdxSubMeas strategy.pointMeasurementB)
            (mainFormalError params k eps) ∧
          ConsRel strategy.state (uniformDistribution Unit)
            (constSubMeasFamily G_A.toSubMeas)
            (constSubMeasFamily G_B.toSubMeas)
            (mainFormalError params k eps) := by
  let hpasses : strategy.PassesLowIndividualDegreeTest eps := ⟨hpass⟩
  exact mainFormalConclusion params strategy eps hpasses k hk hk0
end
end MIPStarRE.LDT.Test

/- MIPRE.Background.LIDT.Bridge.Defect -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Bridge, part 5: consistency defects of complete measurements

Generic facts about MIPStarRE's bipartite consistency defect
`qBipartiteConsDefect ψ A B = max 0 (⟨A_tot ⊗ B_tot⟩ − ∑ₐ ⟨A_a ⊗ B_a⟩)` when the
measurements `A`, `B` are complete (`total = 1`) and the state is normalized:

* the defect is `1 − ∑ₐ ⟨A_a ⊗ B_a⟩`, and equals the off-diagonal mass
  `∑_{a ≠ b} ⟨A_a ⊗ B_b⟩` (`qBipartiteConsDefect_eq_offDiagonal`);
* for coarse-grainings `postprocess A f`, `postprocess B g`, the matching mass is
  `∑_{a, b : f a = g b} ⟨A_a ⊗ B_b⟩` (`qBipartiteMatchMass_postprocess`), so the defect is
  bounded by `1 − acc` whenever `acc` is a sum of some of the terms `⟨A_a ⊗ B_b⟩` with
  `f a = g b` (`qBipartiteConsDefect_postprocess_le`).

These are the two facts through which the game's acceptance probability
(`Bridge.Value`) and our `inconsistency` (`Bridge.Consistency`) are compared with the
MIPStarRE quantities.
-/

open MIPStarRE.LDT
open scoped MatrixOrder

namespace MIPRE.LIDT.Bridge

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Expectation values of tensor products of measurement operators are nonnegative. -/
theorem ev_opTensor_outcome_nonneg (ψ : QuantumState (ιA × ιB)) (A : SubMeas α ιA)
    (B : SubMeas β ιB) (a : α) (b : β) :
    0 ≤ ev ψ (opTensor (A.outcome a) (B.outcome b)) :=
  ev_nonneg_of_psd ψ _ (opTensor_nonneg (A.outcome_pos a) (B.outcome_pos b))

/-- The total mass of two complete measurements on a normalized state is one. -/
theorem sum_ev_opTensor_outcome (ψ : QuantumState (ιA × ιB)) (hψ : ψ.IsNormalized)
    (A : SubMeas α ιA) (B : SubMeas β ιB) (hA : A.total = 1) (hB : B.total = 1) :
    ∑ a, ∑ b, ev ψ (opTensor (A.outcome a) (B.outcome b)) = 1 := by
  have h : ∑ a, ∑ b, opTensor (A.outcome a) (B.outcome b) =
      (1 : MIPStarRE.Quantum.Op (ιA × ιB)) := by
    simp_rw [← opTensor_sum_right_univ, ← opTensor_sum_left_univ, A.sum_eq_total, B.sum_eq_total,
      hA, hB]
    exact Matrix.one_kronecker_one
  rw [← ev_one_of_isNormalized ψ hψ, ← h, ev_sum]
  exact Finset.sum_congr rfl fun a _ => (ev_sum ψ _).symm

/-- The matching mass of two coarse-grained measurements. -/
theorem qBipartiteMatchMass_postprocess [DecidableEq γ] (ψ : QuantumState (ιA × ιB))
    (A : SubMeas α ιA) (B : SubMeas β ιB) (f : α → γ) (g : β → γ) :
    qBipartiteMatchMass ψ (postprocess A f) (postprocess B g) =
      ∑ a, ∑ b, if f a = g b then ev ψ (opTensor (A.outcome a) (B.outcome b)) else 0 := by
  simp only [qBipartiteMatchMass, SubMeas.postprocess_outcome, opTensor_sum_left_finset,
    opTensor_sum_right_finset, ev_finset_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_comm

/-- The matching mass of two complete measurements is at most one. -/
theorem qBipartiteMatchMass_le_one (ψ : QuantumState (ιA × ιB)) (hψ : ψ.IsNormalized)
    (A : SubMeas α ιA) (B : SubMeas α ιB) (hA : A.total = 1) (hB : B.total = 1) :
    qBipartiteMatchMass ψ A B ≤ 1 := by
  rw [← sum_ev_opTensor_outcome ψ hψ A B hA hB]
  unfold qBipartiteMatchMass
  refine Finset.sum_le_sum fun a _ => ?_
  exact Finset.single_le_sum (fun b _ => ev_opTensor_outcome_nonneg ψ A B a b) (Finset.mem_univ a)

/-- For complete measurements on a normalized state the defect is `1 − matching mass`. -/
theorem qBipartiteConsDefect_of_complete (ψ : QuantumState (ιA × ιB)) (hψ : ψ.IsNormalized)
    (A : SubMeas α ιA) (B : SubMeas α ιB) (hA : A.total = 1) (hB : B.total = 1) :
    qBipartiteConsDefect ψ A B = 1 - qBipartiteMatchMass ψ A B := by
  have h1 : ev ψ (opTensor A.total B.total) = 1 := by
    rw [hA, hB, show opTensor (1 : MIPStarRE.Quantum.Op ιA) (1 : MIPStarRE.Quantum.Op ιB) = 1 from
      Matrix.one_kronecker_one]
    exact ev_one_of_isNormalized ψ hψ
  simp only [qBipartiteConsDefect, h1]
  exact max_eq_right (sub_nonneg.mpr (qBipartiteMatchMass_le_one ψ hψ A B hA hB))

/-- For complete measurements on a normalized state the defect is the off-diagonal mass. -/
theorem qBipartiteConsDefect_eq_offDiagonal [DecidableEq α] (ψ : QuantumState (ιA × ιB))
    (hψ : ψ.IsNormalized) (A : SubMeas α ιA) (B : SubMeas α ιB) (hA : A.total = 1)
    (hB : B.total = 1) :
    qBipartiteConsDefect ψ A B =
      ∑ a, ∑ b, if a = b then 0 else ev ψ (opTensor (A.outcome a) (B.outcome b)) := by
  rw [qBipartiteConsDefect_of_complete ψ hψ A B hA hB, ← sum_ev_opTensor_outcome ψ hψ A B hA hB]
  unfold qBipartiteMatchMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ b, (if a = b then (0 : ℝ) else ev ψ (opTensor (A.outcome a) (B.outcome b))) =
      ev ψ (opTensor (A.outcome a) (B.outcome b)) -
        if a = b then ev ψ (opTensor (A.outcome a) (B.outcome b)) else 0 := by
    intro b; split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The defect of two coarse-grainings of complete measurements is at most `1 − acc` for
any acceptance mass `acc` made of terms that force equal coarse-grained outcomes. -/
theorem qBipartiteConsDefect_postprocess_le [DecidableEq γ] (ψ : QuantumState (ιA × ιB))
    (hψ : ψ.IsNormalized)
    (A : SubMeas α ιA) (B : SubMeas β ιB) (hA : A.total = 1) (hB : B.total = 1)
    (f : α → γ) (g : β → γ) (D : α → β → Prop) [DecidableRel D] (hD : ∀ a b, D a b → f a = g b) :
    qBipartiteConsDefect ψ (postprocess A f) (postprocess B g) ≤
      1 - ∑ a, ∑ b, if D a b then ev ψ (opTensor (A.outcome a) (B.outcome b)) else 0 := by
  rw [qBipartiteConsDefect_of_complete ψ hψ _ _ (by simpa [postprocess] using hA)
    (by simpa [postprocess] using hB), qBipartiteMatchMass_postprocess]
  refine sub_le_sub_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) 1
  by_cases h : D a b
  · rw [if_pos h, if_pos (hD a b h)]
  · rw [if_neg h]
    by_cases h' : f a = g b
    · rw [if_pos h']
      exact ev_opTensor_outcome_nonneg ψ A B a b
    · rw [if_neg h']

/-! ## Averages over uniform distributions -/

/-- The consistency error under the uniform distribution is the average of the defects. -/
theorem bipartiteConsError_uniform {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {ιA ιB α : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype α]
    (ψ : QuantumState (ιA × ιB)) (A : IdxSubMeas X α ιA) (B : IdxSubMeas X α ιB) :
    bipartiteConsError ψ (uniformDistribution X) A B =
      (1 / (Fintype.card X : ℝ)) * ∑ x, qBipartiteConsDefect ψ (A x) (B x) := by
  classical
  unfold bipartiteConsError avgOver uniformDistribution
  simp only [Distribution.uniformOnFinset_support, Distribution.uniformOnFinset_weight,
    Finset.mem_univ, if_true, Finset.card_univ, Finset.mul_sum]

end MIPRE.LIDT.Bridge

end

/- MIPRE.Background.LIDT.Bridge.Field -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Bridge, part 1: parameters and the field coding

The MIPStarRE development works with a coded field `Fq params := Fin params.q` together
with a `FieldModel params.q` instance carrying an actual field `K` and an equivalence
`K ≃ Fin q`; all arithmetic is transported through the coding (`encodeScalar`,
`decodeScalar`, `addCoord`, ...). This file instantiates that setup for our finite field
`F`: the parameters `lidtParams F m d` (with `q = Fintype.card F`) and the field model
with `K := F`, and it records how the coding interacts with points, lines and the
arithmetic of `F`.
-/

open MIPStarRE.LDT

noncomputable section

namespace MIPRE.LIDT.Bridge

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) [NeZero m]

/-- The MIPStarRE parameters of the `(m, q, d)` test, `q = |F|`. -/
abbrev lidtParams : Parameters where
  m := m
  q := Fintype.card F
  d := d
  hm := NeZero.pos m
  hq := Fintype.card_pos
  hqPrimePower := by
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' (K := F)
    exact ⟨p, n, hp, n.pos, hcard⟩

/-- The field model with carrier `F` itself, coded by an arbitrary enumeration. -/
instance fieldModel : FieldModel (Fintype.card F) where
  K := F
  instField := inferInstance
  instFintype := inferInstance
  instDecidableEq := inferInstance
  equiv := Fintype.equivFin F

variable {F m d}

/-! ## Coding of scalars and points -/

/-- Encode a scalar of `F` into the coded field of the parameters. -/
abbrev enc (x : F) : Fq (lidtParams F m d) := encodeScalar (params := lidtParams F m d) x

/-- Decode a coded scalar into `F`. -/
abbrev dec (x : Fq (lidtParams F m d)) : F := decodeScalar (params := lidtParams F m d) x

/-- Encode a point of `F^m`. -/
abbrev encP (u : Point F m) : MIPStarRE.LDT.Point (lidtParams F m d) := fun i => enc (u i)

/-- Decode a coded point. -/
abbrev decP (u : MIPStarRE.LDT.Point (lidtParams F m d)) : Point F m := fun i => dec (u i)

@[simp] theorem dec_enc (x : F) : dec (enc (m := m) (d := d) x) = x :=
  decode_encodeScalar (params := lidtParams F m d) x

@[simp] theorem enc_dec (x : Fq (lidtParams F m d)) : enc (dec x) = x :=
  encode_decodeScalar (params := lidtParams F m d) x

theorem enc_injective : Function.Injective (enc (F := F) (m := m) (d := d)) :=
  fun x y h => by simpa using congrArg dec h

@[simp] theorem decP_encP (u : Point F m) : decP (encP (d := d) u) = u := by
  funext i; simp

@[simp] theorem encP_decP (u : MIPStarRE.LDT.Point (lidtParams F m d)) : encP (decP u) = u := by
  funext i; simp

/-- The coding of points, as an equivalence. -/
def pointEquiv : Point F m ≃ MIPStarRE.LDT.Point (lidtParams F m d) where
  toFun := encP
  invFun := decP
  left_inv := decP_encP
  right_inv := encP_decP

@[simp] theorem pointEquiv_apply (u : Point F m) : pointEquiv (d := d) u = encP u := rfl
@[simp] theorem pointEquiv_symm_apply (u : MIPStarRE.LDT.Point (lidtParams F m d)) :
    (pointEquiv (F := F) (m := m) (d := d)).symm u = decP u := rfl

/-- The coding of scalars, as an equivalence. -/
def scalarEquiv : F ≃ Fq (lidtParams F m d) where
  toFun := enc
  invFun := dec
  left_inv := dec_enc
  right_inv := enc_dec

@[simp] theorem scalarEquiv_apply (x : F) : scalarEquiv (m := m) (d := d) x = enc x := rfl
@[simp] theorem scalarEquiv_symm_apply (x : Fq (lidtParams F m d)) :
    (scalarEquiv (F := F) (m := m) (d := d)).symm x = dec x := rfl

@[simp] theorem decodePoint_eq (u : MIPStarRE.LDT.Point (lidtParams F m d)) :
    decodePoint (params := lidtParams F m d) u = decP u := rfl

/-! ## Arithmetic through the coding -/

@[simp] theorem dec_zeroCoord : dec (zeroCoord (params := lidtParams F m d)) = (0 : F) := by
  simp [zeroCoord]

@[simp] theorem dec_addCoord (x y : Fq (lidtParams F m d)) :
    dec (addCoord x y) = dec x + dec y := by
  simp [addCoord]

@[simp] theorem dec_mulCoord (x y : Fq (lidtParams F m d)) :
    dec (mulCoord x y) = dec x * dec y := by
  simp [mulCoord]

@[simp] theorem decP_addPoint (u v : MIPStarRE.LDT.Point (lidtParams F m d)) :
    decP (addPoint u v) = decP u + decP v := by
  funext i
  show dec (addCoord (u i) (v i)) = dec (u i) + dec (v i)
  exact dec_addCoord _ _

@[simp] theorem decP_smulPoint (t : Fq (lidtParams F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) :
    decP (smulPoint t u) = dec t • decP u := by
  funext i
  show dec (mulCoord t (u i)) = dec t * dec (u i)
  exact dec_mulCoord _ _

@[simp] theorem decP_zeroPoint : decP (zeroPoint (params := lidtParams F m d)) = (0 : Point F m) := by
  funext i
  show dec zeroCoord = 0
  exact dec_zeroCoord

/-- The decoded point at parameter `t` of an axis-parallel line. -/
theorem decP_axis_pointAt (ℓ : AxisParallelLine (lidtParams F m d)) (t : Fq (lidtParams F m d)) :
    decP (ℓ.pointAt t) = decP ℓ.base + dec t • Pi.single ℓ.direction (1 : F) := by
  funext i
  by_cases h : i = ℓ.direction
  · show dec (if i = ℓ.direction then addCoord (ℓ.base i) t else ℓ.base i) = _
    simp [h]
  · show dec (if i = ℓ.direction then addCoord (ℓ.base i) t else ℓ.base i) = _
    simp [h]

/-- The decoded point at parameter `t` of a diagonal line. -/
theorem decP_diag_pointAt (ℓ : DiagonalLine (lidtParams F m d)) (t : Fq (lidtParams F m d)) :
    decP (ℓ.pointAt t) = decP ℓ.base + dec t • decP ℓ.direction := by
  show decP (addPoint ℓ.base (smulPoint t ℓ.direction)) = _
  rw [decP_addPoint, decP_smulPoint]

end MIPRE.LIDT.Bridge

end

end

/- MIPRE.Background.LIDT.Bridge.Polynomial -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Bridge, part 2: polynomial answer alphabets

Our answer alphabets are coefficient vectors (`LinePoly F n := Fin (n+1) → F`) and
coefficient tables (`LowIndDegPoly := (Fin m → Fin (d+1)) → F`); the MIPStarRE
development uses subtypes of Mathlib's `Polynomial` and `MvPolynomial` with degree
bounds (`AxisLinePolynomial`, `DiagonalLinePolynomial`, `MIPStarRE.LDT.Polynomial`).
This file provides the equivalences between the two, and shows that evaluation is
compatible with them through the field coding.
-/

open MIPStarRE.LDT (encodeScalar decodeScalar evalLinePolynomialModel evalPolynomialModel)

noncomputable section

namespace MIPRE.LIDT.Bridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-! ## Univariate polynomials from coefficient vectors -/

/-- The univariate polynomial with the given coefficients. -/
def ofCoeffs {n : ℕ} (c : LinePoly F n) : _root_.Polynomial F :=
  ∑ i, _root_.Polynomial.C (c i) * _root_.Polynomial.X ^ (i : ℕ)

omit [Fintype F] [DecidableEq F] in
theorem natDegree_ofCoeffs_le {n : ℕ} (c : LinePoly F n) : (ofCoeffs c).natDegree ≤ n :=
  _root_.Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (_root_.Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)

omit [Fintype F] [DecidableEq F] in
theorem coeff_ofCoeffs {n : ℕ} (c : LinePoly F n) (i : Fin (n + 1)) :
    (ofCoeffs c).coeff i = c i := by
  simp [ofCoeffs, _root_.Polynomial.finsetSum_coeff, Fin.val_inj]

omit [Fintype F] [DecidableEq F] in
theorem ofCoeffs_coeff {n : ℕ} (p : _root_.Polynomial F) (hp : p.natDegree ≤ n) :
    ofCoeffs (fun i : Fin (n + 1) => p.coeff i) = p := by
  ext k
  by_cases hk : k ≤ n
  · exact coeff_ofCoeffs (fun i : Fin (n + 1) => p.coeff i) ⟨k, Nat.lt_succ_of_le hk⟩
  · push Not at hk
    rw [_root_.Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_ofCoeffs_le _) hk),
      _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hk)]

omit [Fintype F] [DecidableEq F] in
theorem eval_ofCoeffs {n : ℕ} (c : LinePoly F n) (t : F) :
    (ofCoeffs c).eval t = c.eval t := by
  simp [ofCoeffs, LinePoly.eval, _root_.Polynomial.eval_finsetSum]

/-- Axis-line answers: coefficient vectors of length `d + 1` versus polynomials of degree
at most `d`. -/
def axisEquiv : LinePoly F d ≃ MIPStarRE.LDT.AxisLinePolynomial (lidtParams F m d) where
  toFun c := ⟨ofCoeffs c, natDegree_ofCoeffs_le c⟩
  invFun f := fun i => f.poly.coeff i
  left_inv c := funext fun i => coeff_ofCoeffs c i
  right_inv f := MIPStarRE.LDT.AxisLinePolynomial.ext (ofCoeffs_coeff f.poly f.degreeBounded)

/-- Diagonal-line answers: coefficient vectors of length `m·d + 1` versus polynomials of
degree at most `m·d`. -/
def diagEquiv : LinePoly F (m * d) ≃ MIPStarRE.LDT.DiagonalLinePolynomial (lidtParams F m d) where
  toFun c := ⟨ofCoeffs c, natDegree_ofCoeffs_le c⟩
  invFun f := fun i => f.poly.coeff i
  left_inv c := funext fun i => coeff_ofCoeffs c i
  right_inv f := MIPStarRE.LDT.DiagonalLinePolynomial.ext (ofCoeffs_coeff f.poly f.degreeBounded)

@[simp] theorem axisEquiv_poly (c : LinePoly F d) :
    (axisEquiv (m := m) c).poly = ofCoeffs c := rfl

@[simp] theorem diagEquiv_poly (c : LinePoly F (m * d)) :
    (diagEquiv (d := d) c).poly = ofCoeffs c := rfl

/-! ## Multivariate polynomials from coefficient tables -/

/-- The exponent vector of a monomial index. -/
def expo (e : Fin m → Fin (d + 1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

omit [NeZero m] in
@[simp] theorem expo_apply (e : Fin m → Fin (d + 1)) (i : Fin m) : expo e i = e i := by
  simp [expo]

omit [NeZero m] in
theorem expo_injective : Function.Injective (expo (m := m) (d := d)) := by
  intro e e' h
  funext i
  simpa [Fin.val_inj] using congrArg (fun s : Fin m →₀ ℕ => s i) h

/-- The multivariate polynomial with the given coefficient table. -/
def toMv (c : LowIndDegPoly (F := F) (m := m) (d := d)) : MvPolynomial (Fin m) F :=
  ∑ e, MvPolynomial.monomial (expo e) (c e)

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem coeff_toMv (c : LowIndDegPoly (F := F) (m := m) (d := d)) (e : Fin m → Fin (d + 1)) :
    (toMv c).coeff (expo e) = c e := by
  simp [toMv, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, expo_injective.eq_iff]

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem coeff_toMv_of_not_le (c : LowIndDegPoly (F := F) (m := m) (d := d)) (s : Fin m →₀ ℕ)
    (hs : ¬ ∀ i, s i ≤ d) : (toMv c).coeff s = 0 := by
  simp only [toMv, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [if_neg]
  intro h
  apply hs
  intro i
  rw [← h, expo_apply]
  exact Nat.lt_succ_iff.mp (e i).isLt

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem degreeOf_toMv_le (c : LowIndDegPoly (F := F) (m := m) (d := d)) (i : Fin m) :
    (toMv c).degreeOf i ≤ d := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro s hs
  by_contra h
  exact MvPolynomial.mem_support_iff.mp hs
    (coeff_toMv_of_not_le c s fun h' => h (h' i))

omit [Fintype F] [DecidableEq F] [NeZero m] in
/-- A polynomial of bounded individual degree is determined by its coefficient table. -/
theorem toMv_coeff (p : MvPolynomial (Fin m) F) (hp : ∀ i, p.degreeOf i ≤ d) :
    toMv (fun e : Fin m → Fin (d + 1) => p.coeff (expo e)) = p := by
  refine MvPolynomial.ext _ _ fun s => ?_
  by_cases hs : ∀ i, s i ≤ d
  · have : s = expo fun i => (⟨s i, Nat.lt_succ_of_le (hs i)⟩ : Fin (d + 1)) := by
      ext i; simp
    rw [this, coeff_toMv]
  · rw [coeff_toMv_of_not_le _ s hs]
    by_contra h
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    have := MvPolynomial.degreeOf_le_iff.mp (hp i) s
      (MvPolynomial.mem_support_iff.mpr (Ne.symm h))
    omega

/-- Extensionality for MIPStarRE's global polynomial answers. -/
theorem polynomial_ext {g g' : MIPStarRE.LDT.Polynomial (lidtParams F m d)} (h : g.poly = g'.poly) :
    g = g' := by
  cases g; cases g'; cases h; rfl

/-- Global answers: coefficient tables versus polynomials of individual degree at most
`d`. -/
def lowIndDegEquiv :
    LowIndDegPoly (F := F) (m := m) (d := d) ≃ MIPStarRE.LDT.Polynomial (lidtParams F m d) where
  toFun c := ⟨toMv c, degreeOf_toMv_le c⟩
  invFun g := fun e => g.poly.coeff (expo e)
  left_inv c := funext fun e => coeff_toMv c e
  right_inv g := polynomial_ext (toMv_coeff g.poly g.lowIndividualDegree)

@[simp] theorem lowIndDegEquiv_poly (c : LowIndDegPoly (F := F) (m := m) (d := d)) :
    (lowIndDegEquiv c).poly = toMv c := rfl

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem eval_toMv (c : LowIndDegPoly (F := F) (m := m) (d := d)) (u : Point F m) :
    MvPolynomial.eval u (toMv c) = c.eval u := by
  simp only [toMv, map_sum, MvPolynomial.eval_monomial, LowIndDegPoly.eval]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ fun i => pow_zero (u i)]
  simp

/-- Evaluating a global answer at a coded point. -/
theorem lowIndDegEquiv_apply_encP (c : LowIndDegPoly (F := F) (m := m) (d := d))
    (u : Point F m) :
    (lowIndDegEquiv c) (encP u) = enc (c.eval u) := by
  change evalPolynomialModel _ _ _ = _
  simp [evalPolynomialModel, eval_toMv]

end MIPRE.LIDT.Bridge

end

end

/- MIPRE.Background.LIDT.Bridge.Measurement -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

-- Lean v4.33's transparency check breaks `dif_pos`/`dif_neg` rewrites in this file
-- (the same failure Mathlib patches with this option on affected declarations).
set_option backward.isDefEq.respectTransparency false

/-!
# Bridge, part 3: measurements

A strategy for our game carries one projective measurement per question, with outcomes
in `Answer F m d`. The MIPStarRE strategy container `ProjStrat` wants instead

* point measurements with outcomes in the coded field,
* a measurement for *every* presentation `(base, direction)` of an axis-parallel line,
  with outcomes the polynomials of degree `≤ d` in the parameter of that presentation,
  covariant under rebasing the presentation (`AxisParallelMeasurementReparamInvariant`),
* and likewise for diagonal lines.

This file builds these from the strategy's measurements at the *canonical* line
questions: the measurement at a presentation `ℓ` is the coarse-graining
(`ProjMeas.postprocess`) of the measurement at the canonical question of `ℓ` along the
map sending an answer `g` (a polynomial in the canonical parameter `s`) to the polynomial
`t ↦ g(b + c·t)` in the parameter `t` of `ℓ`, where `s = b + c·t` is the change of
parameters. Covariance under rebasing then follows from the composition law
`affine_comp_shift`, and ill-typed answers are sent to the zero polynomial.
-/

open MIPStarRE.LDT (Fq ProjMeas SubMeas Measurement IdxProjMeas AxisParallelLine DiagonalLine
  AxisLinePolynomial DiagonalLinePolynomial AxisParallelMeasurementReparamInvariant
  DiagonalMeasurementReparamInvariant decodeScalar encodeScalar zeroCoord)
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace MIPRE.LIDT

/-! ## Lemmas on canonical lines -/

namespace Line

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- `Fin.find` only depends on the predicate. -/
theorem find_congr {p q : Fin m → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∃ k, p k) (hq : ∃ k, q k) (h : ∀ k, p k ↔ q k) :
    Fin.find p hp = Fin.find q hq := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact Fin.find_min hp hlt ((h _).mpr (Fin.find_spec hq))
  · by_contra hlt
    push Not at hlt
    exact Fin.find_min hq hlt ((h _).mp (Fin.find_spec hp))

omit [Fintype F] in
/-- The canonical presentation only depends on the line. -/
theorem through_add_smul (u v : Point F m) (t : F) :
    through (u + t • v) v = through u v := by
  unfold through
  split_ifs with h
  · have hj : v (Fin.find (fun j => v j ≠ 0) h) ≠ 0 := Fin.find_spec h
    simp only [Prod.mk.injEq, and_true]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · have hv : v = 0 := by
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    simp [hv]

omit [Fintype F] in
/-- The parameter of the base point on its canonical presentation. -/
theorem param_through (u v : Point F m) :
    (through u v).param u =
      if h : ∃ j, v j ≠ 0 then u (Fin.find (fun j => v j ≠ 0) h) else 0 := by
  unfold through param
  by_cases h : ∃ j, v j ≠ 0
  · have hj : v (Fin.find (fun j => v j ≠ 0) h) ≠ 0 := Fin.find_spec h
    have hiff : ∀ k, ((v (Fin.find (fun j => v j ≠ 0) h))⁻¹ • v) k ≠ 0 ↔ v k ≠ 0 :=
      fun k => by simp [hj]
    simp only [dif_pos h]
    split_ifs with h'
    · congr 1
      exact find_congr h' h hiff
    · exact absurd ⟨_, (hiff _).mpr hj⟩ h'
  · simp only [dif_neg h]
    split_ifs with h'
    · simp at h'
    · rfl

omit [Fintype F] in
/-- The parameter of a point on its canonical axis-parallel line is its coordinate in the
direction of the line. -/
theorem param_through_single (u : Point F m) (i : Fin m) :
    (through u (Pi.single i 1)).param u = u i := by
  have h : ∃ j, Pi.single (M := fun _ => F) i 1 j ≠ 0 := ⟨i, by simp⟩
  rw [param_through, dif_pos h]
  congr 1
  have hs := Fin.find_spec h
  by_contra hne
  exact hs (Pi.single_eq_of_ne hne 1)

end Line

namespace Bridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-! ## From projective measurement families to MIPStarRE measurements -/

/-- The measurement for the question `x` of a projective family on `ℂ^{n×n}`, as a
MIPStarRE projective measurement. -/
def toProjMeas {X A n : Type*} [Fintype A] [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (x : X) : ProjMeas A n where
  outcome := P.M x
  total := 1
  outcome_pos a := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (P.M x a)
    rw [← Matrix.star_eq_conjTranspose, P.selfAdjoint x a, P.projective x a] at h
    exact Matrix.nonneg_iff_posSemidef.mpr h
  sum_eq_total := P.normalized x
  total_le_one := le_rfl
  total_eq_one := rfl
  proj := P.projective x

@[simp] theorem toProjMeas_outcome {X A n : Type*} [Fintype A] [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (x : X) (a : A) :
    (toProjMeas P x).outcome a = P.M x a := rfl

@[simp] theorem toProjMeas_total {X A n : Type*} [Fintype A] [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (x : X) :
    (toProjMeas P x).total = 1 := rfl

/-- Two coarse-grainings of the same measurement agree on outcomes whose fibers agree. -/
theorem postprocess_outcome_congr {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] (M : ProjMeas α ι) (φ φ' : α → β) (b b' : β)
    (h : ∀ a, φ' a = b' ↔ φ a = b) :
    (M.postprocess φ').outcome b' = (M.postprocess φ).outcome b := by
  classical
  change (MIPStarRE.LDT.postprocess M.toSubMeas φ').outcome b' =
    (MIPStarRE.LDT.postprocess M.toSubMeas φ).outcome b
  simp only [MIPStarRE.LDT.SubMeas.postprocess_outcome]
  exact Finset.sum_congr (Finset.filter_congr fun a _ => h a) fun _ _ => rfl

/-! ## Affine reparametrization of line answers -/

/-- Substitute `b + c·X` into a univariate polynomial. -/
def affine (g : _root_.Polynomial F) (b c : F) : _root_.Polynomial F :=
  g.comp (_root_.Polynomial.C b + _root_.Polynomial.C c * _root_.Polynomial.X)

omit [Fintype F] [DecidableEq F] in
theorem natDegree_affine_le {g : _root_.Polynomial F} {k : ℕ} (hg : g.natDegree ≤ k)
    (b c : F) : (affine g b c).natDegree ≤ k := by
  refine _root_.Polynomial.natDegree_comp_le.trans ?_
  have h1 : (_root_.Polynomial.C b + _root_.Polynomial.C c * _root_.Polynomial.X).natDegree ≤ 1 :=
    (_root_.Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((_root_.Polynomial.natDegree_C_mul_le _ _).trans _root_.Polynomial.natDegree_X_le))
  calc g.natDegree * (_root_.Polynomial.C b + _root_.Polynomial.C c * _root_.Polynomial.X).natDegree
      ≤ k * 1 := Nat.mul_le_mul hg h1
    _ = k := mul_one k

omit [Fintype F] [DecidableEq F] in
/-- Shifting the parameter of an affinely reparametrized polynomial. -/
theorem affine_comp_shift (g : _root_.Polynomial F) (b c t : F) :
    (affine g b c).comp (_root_.Polynomial.C t + _root_.Polynomial.X) = affine g (b + c * t) c := by
  simp only [affine, _root_.Polynomial.comp_assoc]
  congr 1
  simp only [_root_.Polynomial.add_comp, _root_.Polynomial.mul_comp, _root_.Polynomial.C_comp,
    _root_.Polynomial.X_comp, _root_.Polynomial.C_add, _root_.Polynomial.C_mul]
  ring

omit [Fintype F] [DecidableEq F] in
@[simp] theorem eval_affine (g : _root_.Polynomial F) (b c t : F) :
    (affine g b c).eval t = g.eval (b + c * t) := by
  simp [affine, _root_.Polynomial.eval_comp]

/-- The univariate polynomial of degree `≤ d` answered to an axis-parallel line question
(`0` for ill-typed answers). -/
def axisPolyOf : Answer F m d → _root_.Polynomial F
  | .axisPoly c => ofCoeffs c
  | _ => 0

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem natDegree_axisPolyOf_le (a : Answer F m d) : (axisPolyOf a).natDegree ≤ d := by
  cases a <;> simp [axisPolyOf, natDegree_ofCoeffs_le]

/-- The univariate polynomial of degree `≤ m·d` answered to a diagonal line question
(`0` for ill-typed answers). -/
def diagPolyOf : Answer F m d → _root_.Polynomial F
  | .diagPoly c => ofCoeffs c
  | _ => 0

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem natDegree_diagPolyOf_le (a : Answer F m d) : (diagPolyOf a).natDegree ≤ m * d := by
  cases a <;> simp [diagPolyOf, natDegree_ofCoeffs_le]

/-- The axis-line answer, in the parameter `t` of a presentation whose base point has
parameter `b` on the canonical line (so that `s = b + t`), read from an answer of the
strategy at the canonical question. -/
def axisAnswer (b : F) (a : Answer F m d) : AxisLinePolynomial (lidtParams F m d) :=
  ⟨affine (axisPolyOf a) b 1, natDegree_affine_le (natDegree_axisPolyOf_le a) b 1⟩

/-- The diagonal-line answer, in the parameter `t` of a presentation related to the
canonical parameter by `s = b + c·t`, read from an answer of the strategy at the
canonical question. -/
def diagAnswer (b c : F) (a : Answer F m d) : DiagonalLinePolynomial (lidtParams F m d) :=
  ⟨affine (diagPolyOf a) b c, natDegree_affine_le (natDegree_diagPolyOf_le a) b c⟩

theorem axisAnswer_reparamAt (b : F) (a : Answer F m d) (t : Fq (lidtParams F m d)) :
    (axisAnswer b a).reparamAt t = axisAnswer (b + dec t) a := by
  apply AxisLinePolynomial.ext
  change (affine _ b 1).comp (_root_.Polynomial.C (decodeScalar t) + _root_.Polynomial.X) =
    affine _ (b + dec t) 1
  -- `rw [affine_comp_shift]` no longer finds its pattern under Lean v4.33; use the lemma
  -- as a term, up to `1 * s = s`.
  exact (affine_comp_shift _ _ _ _).trans
    (congrArg (fun s => affine (axisPolyOf a) (b + s) 1) (one_mul _))

theorem diagAnswer_reparamAt (b c : F) (a : Answer F m d) (t : Fq (lidtParams F m d)) :
    (diagAnswer b c a).reparamAt t = diagAnswer (b + c * dec t) c a := by
  apply DiagonalLinePolynomial.ext
  change (affine _ b c).comp (_root_.Polynomial.C (decodeScalar t) + _root_.Polynomial.X) =
    affine _ (b + c * dec t) c
  exact affine_comp_shift _ _ _ _

/-- The value at the coded parameter `0` of an axis-line answer. -/
theorem axisAnswer_zeroCoord (b : F) (a : Answer F m d) :
    (axisAnswer b a) (zeroCoord (params := lidtParams F m d)) = enc ((axisPolyOf a).eval b) := by
  change MIPStarRE.LDT.evalLinePolynomialModel _ _ _ = _
  simp [MIPStarRE.LDT.evalLinePolynomialModel, axisAnswer]

/-- The value at the coded parameter `0` of a diagonal-line answer. -/
theorem diagAnswer_zeroCoord (b c : F) (a : Answer F m d) :
    (diagAnswer b c a) (zeroCoord (params := lidtParams F m d)) = enc ((diagPolyOf a).eval b) := by
  change MIPStarRE.LDT.evalLinePolynomialModel _ _ _ = _
  simp [MIPStarRE.LDT.evalLinePolynomialModel, diagAnswer]

/-! ## Line measurement families -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The canonical line of an axis-parallel line presentation. -/
def axisCanon (ℓ : AxisParallelLine (lidtParams F m d)) : Line F m :=
  Line.through (decP ℓ.base) (Pi.single ℓ.direction 1)

/-- The parameter, on the canonical line, of the base point of an axis-parallel line
presentation. -/
def axisBase (ℓ : AxisParallelLine (lidtParams F m d)) : F := dec (ℓ.base ℓ.direction)

/-- The axis-parallel line measurement family induced by a strategy's measurement family. -/
def axisMeas (P : ProjectiveMeasurement (Question F m) (Answer F m d) (Matrix n n ℂ)) :
    IdxProjMeas (AxisParallelLine (lidtParams F m d)) (AxisLinePolynomial (lidtParams F m d)) n :=
  fun ℓ => (toProjMeas P (.axisLine (axisCanon ℓ))).postprocess (axisAnswer (axisBase ℓ))

theorem axisCanon_rebaseAt (ℓ : AxisParallelLine (lidtParams F m d)) (t : Fq (lidtParams F m d)) :
    axisCanon (ℓ.rebaseAt t) = axisCanon ℓ := by
  simp only [axisCanon, AxisParallelLine.rebaseAt, decP_axis_pointAt]
  exact Line.through_add_smul _ _ _

theorem axisBase_rebaseAt (ℓ : AxisParallelLine (lidtParams F m d)) (t : Fq (lidtParams F m d)) :
    axisBase (ℓ.rebaseAt t) = axisBase ℓ + dec t := by
  simp [axisBase, AxisParallelLine.rebaseAt, AxisParallelLine.pointAt]

theorem axisMeas_invariant (P : ProjectiveMeasurement (Question F m) (Answer F m d) (Matrix n n ℂ)) :
    AxisParallelMeasurementReparamInvariant (lidtParams F m d) (axisMeas P) := by
  intro ℓ t f
  simp only [axisMeas, axisCanon_rebaseAt, axisBase_rebaseAt]
  apply postprocess_outcome_congr
  intro a
  rw [← axisAnswer_reparamAt]
  exact (AxisLinePolynomial.reparamAtEquiv t).apply_eq_iff_eq

/-- The canonical line of a diagonal line presentation. -/
def diagCanon (ℓ : DiagonalLine (lidtParams F m d)) : Line F m :=
  Line.through (decP ℓ.base) (decP ℓ.direction)

/-- The change of parameters `s = b + c·t` from a diagonal line presentation to its canonical
line: `b` is the pivot coordinate of the base point and `c` the pivot coordinate of the
direction (`(0, 0)` for a singleton line). -/
def diagData (ℓ : DiagonalLine (lidtParams F m d)) : F × F :=
  if h : ∃ j, decP ℓ.direction j ≠ 0 then
    (decP ℓ.base (Fin.find (fun j => decP ℓ.direction j ≠ 0) h),
      decP ℓ.direction (Fin.find (fun j => decP ℓ.direction j ≠ 0) h))
  else (0, 0)

/-- The diagonal line measurement family induced by a strategy's measurement family. -/
def diagMeas (P : ProjectiveMeasurement (Question F m) (Answer F m d) (Matrix n n ℂ)) :
    IdxProjMeas (DiagonalLine (lidtParams F m d)) (DiagonalLinePolynomial (lidtParams F m d)) n :=
  fun ℓ => (toProjMeas P (.diagLine (diagCanon ℓ))).postprocess
    (diagAnswer (diagData ℓ).1 (diagData ℓ).2)

theorem diagCanon_rebaseAt (ℓ : DiagonalLine (lidtParams F m d)) (t : Fq (lidtParams F m d)) :
    diagCanon (ℓ.rebaseAt t) = diagCanon ℓ := by
  simp only [diagCanon, DiagonalLine.rebaseAt, decP_diag_pointAt]
  exact Line.through_add_smul _ _ _

theorem diagData_rebaseAt (ℓ : DiagonalLine (lidtParams F m d)) (t : Fq (lidtParams F m d)) :
    diagData (ℓ.rebaseAt t) = ((diagData ℓ).1 + (diagData ℓ).2 * dec t, (diagData ℓ).2) := by
  by_cases h : ∃ j, decP ℓ.direction j ≠ 0
  · simp only [diagData, DiagonalLine.rebaseAt, dif_pos h]
    rw [decP_diag_pointAt]
    refine Prod.ext ?_ rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [diagData, DiagonalLine.rebaseAt, dif_neg h]

theorem diagMeas_invariant (P : ProjectiveMeasurement (Question F m) (Answer F m d) (Matrix n n ℂ)) :
    DiagonalMeasurementReparamInvariant (lidtParams F m d) (diagMeas P) := by
  intro ℓ t f
  simp only [diagMeas, diagCanon_rebaseAt, diagData_rebaseAt]
  apply postprocess_outcome_congr
  intro a
  rw [← diagAnswer_reparamAt]
  exact (DiagonalLinePolynomial.reparamAtEquiv t).apply_eq_iff_eq

/-! ## Point measurement families -/

/-- The coded value of an answer to a point question. -/
def codedValue (a : Answer F m d) : Fq (lidtParams F m d) := enc a.toValue

/-- The point measurement family induced by a strategy's measurement family. -/
def pointMeas (P : ProjectiveMeasurement (Question F m) (Answer F m d) (Matrix n n ℂ)) :
    IdxProjMeas (MIPStarRE.LDT.Point (lidtParams F m d)) (Fq (lidtParams F m d)) n :=
  fun u => (toProjMeas P (.point (decP u))).postprocess codedValue

end Bridge

end MIPRE.LIDT

end

end

/- MIPRE.Background.LIDT.Bridge.Strategy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Bridge, part 4: strategies

A tensor-product strategy for our game (`TensorProductStrategy (lidtGame F m d)`) is
packaged as a MIPStarRE two-space projective strategy (`ProjStrat`): the state vector
becomes a pure state (MIPStarRE's density matrices carry the normalization
`τ(ρ) = 1` for the normalized trace, so the density is `dim · |ψ⟩⟨ψ|`), and the
measurement families are those of `MIPRE.Background.LIDT.Bridge.Measurement`.
-/

open MIPStarRE.LDT (ProjStrat QuantumState PureState ev)
open Matrix

noncomputable section

namespace MIPRE.LIDT.Bridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- The index type of a unit vector is nonempty. -/
theorem nonempty_of_unit {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct]
  exact zero_ne_one (this.symm.trans h)

instance (S : TensorProductStrategy (lidtGame F m d)) : Nonempty (Fin S.dA × Fin S.dB) :=
  nonempty_of_unit S.ψ S.ψ_unit

/-- The shared state of a strategy, as a MIPStarRE pure state. -/
def pureState (S : TensorProductStrategy (lidtGame F m d)) : PureState (Fin S.dA × Fin S.dB) :=
  ⟨S.ψ, S.ψ_unit⟩

/-- The MIPStarRE two-space projective strategy induced by a strategy for our game. -/
def toProjStrat (S : TensorProductStrategy (lidtGame F m d)) :
    ProjStrat (lidtParams F m d) (Fin S.dA) (Fin S.dB) where
  state := (pureState S : QuantumState _)
  isNormalized := (pureState S).toQuantumState_isNormalized
  pointMeasurementA := pointMeas S.PA
  axisParallelMeasurementA := axisMeas S.PA
  axisParallelReparamInvariantA := axisMeas_invariant S.PA
  diagonalMeasurementA := diagMeas S.PA
  diagonalReparamInvariantA := diagMeas_invariant S.PA
  pointMeasurementB := pointMeas S.PB
  axisParallelMeasurementB := axisMeas S.PB
  axisParallelReparamInvariantB := axisMeas_invariant S.PB
  diagonalMeasurementB := diagMeas S.PB
  diagonalReparamInvariantB := diagMeas_invariant S.PB

/-- Expectation values in the induced strategy are the Born-rule expectations of `S.ψ`. -/
theorem ev_toProjStrat (S : TensorProductStrategy (lidtGame F m d))
    (X : Matrix (Fin S.dA × Fin S.dB) (Fin S.dA × Fin S.dB) ℂ) :
    ev (toProjStrat S).state X = (star S.ψ ⬝ᵥ (X *ᵥ S.ψ)).re :=
  (pureState S).ev_eq_re_inner X

end MIPRE.LIDT.Bridge

end

end

/- MIPRE.Background.LIDT.Bridge.Value -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Bridge, part 6: the value of a strategy bounds the MIPStarRE failure probability

MIPStarRE's hypothesis is a bound on `lowIndividualDegreeFailureProbability`, a
trace-based surrogate for the failure probability: an average, over the verifier's
samples, of consistency defects between coarse-grained measurements. Our hypothesis is
a bound on the value `S.value` of the strategy in the game. This file shows

  `(toProjStrat S).lowIndividualDegreeFailureProbability ≤ 1 - S.value`.

The value is the sum over samples `s` of `s.weight · acc s` where `acc s` is the
acceptance probability given the questions of `s` (`value_eq_sum`). For each sample the
defect of the corresponding branch is at most the rejection probability `1 - acc s`,
by `qBipartiteConsDefect_postprocess_le`, because acceptance forces the two
coarse-grained outcomes to agree (the coarse-graining of the line answer is its
evaluation at the sampled point, that of the point answer is its value). The branch
weights of the two developments agree, which gives the bound after reindexing the
sample spaces through the field coding.
-/

open MIPStarRE.LDT (ProjStrat QuantumState ev opTensor qBipartiteConsDefect bipartiteConsError
  uniformDistribution avgOver Distribution SubMeas postprocess IdxSubMeas ProjMeas Fq zeroCoord
  AxisParallelLine DiagonalLine)
open scoped Kronecker
open Matrix

noncomputable section

namespace MIPRE.LIDT.Bridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-! ## The value as a sum over samples -/

/-- The Born-rule probability of the answers `(a, b)` to the questions `(x, y)`. -/
def born (S : TensorProductStrategy (lidtGame F m d)) (x y : Question F m) (a b : Answer F m d) :
    ℝ :=
  (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re

theorem born_eq_ev (S : TensorProductStrategy (lidtGame F m d)) (x y : Question F m)
    (a b : Answer F m d) :
    born S x y a b = ev (toProjStrat S).state (opTensor (S.PA.M x a) (S.PB.M y b)) :=
  (ev_toProjStrat S _).symm

/-- The acceptance probability given the questions `(x, y)`. -/
def acc (S : TensorProductStrategy (lidtGame F m d)) (x y : Question F m) : ℝ :=
  ∑ a, ∑ b, if accepts F m d x y a b then born S x y a b else 0

theorem lidtGame_μ (x y : Question F m) :
    (lidtGame F m d).μ x y = ∑ s : Sample F m, s.weight * if s.questions = (x, y) then 1 else 0 :=
  rfl

theorem value_eq_sum (S : TensorProductStrategy (lidtGame F m d)) :
    S.value = ∑ s : Sample F m, s.weight * acc S s.questions.1 s.questions.2 := by
  change ∑ x, ∑ y, ∑ a, ∑ b, (lidtGame F m d).μ x y *
    (if accepts F m d x y a b then (1 : ℝ) else 0) * born S x y a b = _
  have h1 : ∀ x y, ∑ a, ∑ b, (lidtGame F m d).μ x y *
      (if accepts F m d x y a b then (1 : ℝ) else 0) * born S x y a b =
      (lidtGame F m d).μ x y * acc S x y := by
    intro x y
    simp only [acc, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  simp only [h1]
  simp only [lidtGame_μ, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun s => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [ite_mul, one_mul, zero_mul, Prod.mk.eta, Fintype.sum_ite_eq]

theorem one_sub_value (S : TensorProductStrategy (lidtGame F m d)) :
    1 - S.value = ∑ s : Sample F m, s.weight * (1 - acc S s.questions.1 s.questions.2) := by
  rw [value_eq_sum]
  conv_lhs => rw [← Sample.sum_weight (F := F) (m := m)]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]

/-! ## Pointwise bounds -/

/-- The defect of two coarse-grained measurements of a strategy is at most the rejection
probability whenever acceptance forces the coarse-grained outcomes to agree. -/
theorem defect_le_rej (S : TensorProductStrategy (lidtGame F m d)) (x y : Question F m)
    (f g : Answer F m d → Fq (lidtParams F m d))
    (hD : ∀ a b, accepts F m d x y a b = true → f a = g b) :
    qBipartiteConsDefect (toProjStrat S).state (postprocess (toProjMeas S.PA x).toSubMeas f)
      (postprocess (toProjMeas S.PB y).toSubMeas g) ≤ 1 - acc S x y := by
  refine (qBipartiteConsDefect_postprocess_le (toProjStrat S).state (toProjStrat S).isNormalized
    (toProjMeas S.PA x).toSubMeas (toProjMeas S.PB y).toSubMeas rfl rfl f g
    (fun a b => accepts F m d x y a b = true) hD).trans (le_of_eq ?_)
  congr 1
  unfold acc
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [born_eq_ev, toProjMeas_outcome]

/-- The point measurement of player B at a coded point, in coarse-grained form. -/
theorem pointMeasB_eq (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) :
    ((toProjStrat S).pointMeasurementB u).toSubMeas =
      postprocess (toProjMeas S.PB (.point (decP u))).toSubMeas codedValue := rfl

/-- The point measurement of player A at a coded point, in coarse-grained form. -/
theorem pointMeasA_eq (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) :
    ((toProjStrat S).pointMeasurementA u).toSubMeas =
      postprocess (toProjMeas S.PA (.point (decP u))).toSubMeas codedValue := rfl

/-- The axis-parallel line measurement of player A evaluated at the coded parameter `0`,
in coarse-grained form. -/
theorem axisMeasA_zero_eq (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) (i : Fin m) :
    postprocess ((toProjStrat S).axisParallelMeasurementA ⟨u, i⟩).toSubMeas (· zeroCoord) =
      postprocess (toProjMeas S.PA (.axisLine (Line.through (decP u) (Pi.single i 1)))).toSubMeas
        fun a => enc ((axisPolyOf a).eval (decP u i)) := by
  show postprocess (postprocess _ _) _ = _
  rw [MIPStarRE.LDT.SubMeas.postprocess_comp]
  simp only [axisAnswer_zeroCoord]
  rfl

theorem axisMeasB_zero_eq (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) (i : Fin m) :
    postprocess ((toProjStrat S).axisParallelMeasurementB ⟨u, i⟩).toSubMeas (· zeroCoord) =
      postprocess (toProjMeas S.PB (.axisLine (Line.through (decP u) (Pi.single i 1)))).toSubMeas
        fun a => enc ((axisPolyOf a).eval (decP u i)) := by
  show postprocess (postprocess _ _) _ = _
  rw [MIPStarRE.LDT.SubMeas.postprocess_comp]
  simp only [axisAnswer_zeroCoord]
  rfl

/-- The diagonal line measurement of a player evaluated at the coded parameter `0`, in
coarse-grained form: the line answer is read at the parameter of the base point. -/
theorem diagMeas_zero_eq {n : Type*} [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement (Question F m) (Answer F m d) (Matrix n n ℂ))
    (ℓ : DiagonalLine (lidtParams F m d)) :
    postprocess (diagMeas P ℓ).toSubMeas (· zeroCoord) =
      postprocess (toProjMeas P (.diagLine (Line.through (decP ℓ.base) (decP ℓ.direction)))).toSubMeas
        fun a => enc ((diagPolyOf a).eval ((Line.through (decP ℓ.base) (decP ℓ.direction)).param
          (decP ℓ.base))) := by
  show postprocess (postprocess _ _) _ = _
  rw [MIPStarRE.LDT.SubMeas.postprocess_comp]
  simp only [diagAnswer_zeroCoord]
  have : (diagData ℓ).1 = (Line.through (decP ℓ.base) (decP ℓ.direction)).param (decP ℓ.base) := by
    rw [Line.param_through]
    unfold diagData
    split_ifs <;> rfl
  rw [this]
  rfl

omit [NeZero m] in
/-- Acceptance for an axis-parallel line question to A and a point question to B. -/
theorem accepts_axisLine_point (ℓ : Line F m) (x : Point F m) (a b : Answer F m d) :
    accepts F m d (.axisLine ℓ) (.point x) a b = true ↔
      ∃ c v, a = .axisPoly c ∧ b = .value v ∧ ℓ.Mem x ∧ c.eval (ℓ.param x) = v := by
  cases a <;> cases b <;> simp [accepts]
  constructor <;> rintro ⟨h1, h2⟩ <;> first | exact ⟨h2.symm, h1⟩ | exact ⟨h2, h1.symm⟩

omit [NeZero m] in
theorem accepts_point_axisLine (ℓ : Line F m) (x : Point F m) (a b : Answer F m d) :
    accepts F m d (.point x) (.axisLine ℓ) a b = true ↔
      ∃ v c, a = .value v ∧ b = .axisPoly c ∧ ℓ.Mem x ∧ c.eval (ℓ.param x) = v := by
  cases a <;> cases b <;> simp [accepts]
  constructor <;> rintro ⟨h1, h2⟩ <;> first | exact ⟨h2.symm, h1⟩ | exact ⟨h2, h1.symm⟩

omit [NeZero m] in
theorem accepts_point_point (x y : Point F m) (a b : Answer F m d) :
    accepts F m d (.point x) (.point y) a b = true ↔
      ∃ v w, a = .value v ∧ b = .value w ∧ x = y ∧ v = w := by
  cases a <;> cases b <;> simp [accepts]
  constructor <;> rintro ⟨h1, h2⟩ <;> first | exact ⟨h2.symm, h1⟩ | exact ⟨h2, h1.symm⟩

omit [NeZero m] in
theorem accepts_diagLine_point (ℓ : Line F m) (x : Point F m) (a b : Answer F m d) :
    accepts F m d (.diagLine ℓ) (.point x) a b = true ↔
      ∃ c v, a = .diagPoly c ∧ b = .value v ∧ ℓ.Mem x ∧ c.eval (ℓ.param x) = v := by
  cases a <;> cases b <;> simp [accepts]
  constructor <;> rintro ⟨h1, h2⟩ <;> first | exact ⟨h2.symm, h1⟩ | exact ⟨h2, h1.symm⟩

omit [NeZero m] in
theorem accepts_point_diagLine (ℓ : Line F m) (x : Point F m) (a b : Answer F m d) :
    accepts F m d (.point x) (.diagLine ℓ) a b = true ↔
      ∃ v c, a = .value v ∧ b = .diagPoly c ∧ ℓ.Mem x ∧ c.eval (ℓ.param x) = v := by
  cases a <;> cases b <;> simp [accepts]
  constructor <;> rintro ⟨h1, h2⟩ <;> first | exact ⟨h2.symm, h1⟩ | exact ⟨h2, h1.symm⟩

/-- Axis-parallel lines test, line to A. -/
theorem axisA_defect_le (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) (i : Fin m) :
    qBipartiteConsDefect (toProjStrat S).state
      (postprocess ((toProjStrat S).axisParallelMeasurementA ⟨u, i⟩).toSubMeas (· zeroCoord))
      ((toProjStrat S).pointMeasurementB u).toSubMeas ≤
    1 - acc S (.axisLine (Line.through (decP u) (Pi.single i 1))) (.point (decP u)) := by
  rw [axisMeasA_zero_eq, pointMeasB_eq]
  apply defect_le_rej
  intro a b hab
  obtain ⟨c, v, rfl, rfl, -, hcv⟩ := (accepts_axisLine_point _ _ _ _).mp hab
  rw [Line.param_through_single] at hcv
  simp [axisPolyOf, codedValue, Answer.toValue, eval_ofCoeffs, hcv]

/-- Axis-parallel lines test, line to B. -/
theorem axisB_defect_le (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) (i : Fin m) :
    qBipartiteConsDefect (toProjStrat S).state ((toProjStrat S).pointMeasurementA u).toSubMeas
      (postprocess ((toProjStrat S).axisParallelMeasurementB ⟨u, i⟩).toSubMeas (· zeroCoord)) ≤
    1 - acc S (.point (decP u)) (.axisLine (Line.through (decP u) (Pi.single i 1))) := by
  rw [axisMeasB_zero_eq, pointMeasA_eq]
  apply defect_le_rej
  intro a b hab
  obtain ⟨v, c, rfl, rfl, -, hcv⟩ := (accepts_point_axisLine _ _ _ _).mp hab
  rw [Line.param_through_single] at hcv
  simp [axisPolyOf, codedValue, Answer.toValue, eval_ofCoeffs, hcv]

/-- Self-consistency test. -/
theorem point_defect_le (S : TensorProductStrategy (lidtGame F m d))
    (u : MIPStarRE.LDT.Point (lidtParams F m d)) :
    qBipartiteConsDefect (toProjStrat S).state ((toProjStrat S).pointMeasurementA u).toSubMeas
      ((toProjStrat S).pointMeasurementB u).toSubMeas ≤
    1 - acc S (.point (decP u)) (.point (decP u)) := by
  rw [pointMeasA_eq, pointMeasB_eq]
  apply defect_le_rej
  intro a b hab
  obtain ⟨v, w, rfl, rfl, -, rfl⟩ := (accepts_point_point _ _ _ _).mp hab
  rfl

/-- Diagonal lines test, line to A. -/
theorem diagA_defect_le (S : TensorProductStrategy (lidtGame F m d))
    (ℓ : DiagonalLine (lidtParams F m d)) :
    qBipartiteConsDefect (toProjStrat S).state
      (postprocess ((toProjStrat S).diagonalMeasurementA ℓ).toSubMeas (· zeroCoord))
      ((toProjStrat S).pointMeasurementB ℓ.base).toSubMeas ≤
    1 - acc S (.diagLine (Line.through (decP ℓ.base) (decP ℓ.direction))) (.point (decP ℓ.base)) := by
  rw [show (toProjStrat S).diagonalMeasurementA ℓ = diagMeas S.PA ℓ from rfl, diagMeas_zero_eq,
    pointMeasB_eq]
  apply defect_le_rej
  intro a b hab
  obtain ⟨c, v, rfl, rfl, -, hcv⟩ := (accepts_diagLine_point _ _ _ _).mp hab
  simp [diagPolyOf, codedValue, Answer.toValue, eval_ofCoeffs, hcv]

/-- Diagonal lines test, line to B. -/
theorem diagB_defect_le (S : TensorProductStrategy (lidtGame F m d))
    (ℓ : DiagonalLine (lidtParams F m d)) :
    qBipartiteConsDefect (toProjStrat S).state ((toProjStrat S).pointMeasurementA ℓ.base).toSubMeas
      (postprocess ((toProjStrat S).diagonalMeasurementB ℓ).toSubMeas (· zeroCoord)) ≤
    1 - acc S (.point (decP ℓ.base)) (.diagLine (Line.through (decP ℓ.base) (decP ℓ.direction))) := by
  rw [show (toProjStrat S).diagonalMeasurementB ℓ = diagMeas S.PB ℓ from rfl, diagMeas_zero_eq,
    pointMeasA_eq]
  apply defect_le_rej
  intro a b hab
  obtain ⟨v, c, rfl, rfl, -, hcv⟩ := (accepts_point_diagLine _ _ _ _).mp hab
  simp [diagPolyOf, codedValue, Answer.toValue, eval_ofCoeffs, hcv]

/-- The decoded extension of a restricted direction, as sampled in
`lowIndividualDegreeFailureProbability`. -/
theorem decP_extendLam (j : Fin m) (v : Fin (j.val + 1) → F) :
    decP (fun k : Fin m => if h : k.val ≤ j.val then enc (v ⟨k.val, Nat.lt_succ_of_le h⟩)
      else zeroCoord (params := lidtParams F m d)) = Sample.extend v := by
  funext k
  show dec (if h : k.val ≤ j.val then enc (v ⟨k.val, Nat.lt_succ_of_le h⟩) else zeroCoord) = _
  unfold Sample.extend
  split_ifs <;> simp

/-! ## The bound -/

/-- Reindexing a sum over coded restricted directions. -/
theorem sum_fin_fun (j : Fin m) (g : (Fin (j.val + 1) → Fq (lidtParams F m d)) → ℝ) :
    ∑ v', g v' = ∑ v : Fin (j.val + 1) → F, g fun k => enc (v k) :=
  ((Equiv.piCongrRight fun _ => scalarEquiv (F := F) (m := m) (d := d)).sum_comp g).symm

/-- The MIPStarRE consistency defect of the branch of a sample of our game. -/
def mdef (S : TensorProductStrategy (lidtGame F m d)) : Sample F m → ℝ
  | .axis false u i => qBipartiteConsDefect (toProjStrat S).state
      (postprocess ((toProjStrat S).axisParallelMeasurementA ⟨encP u, i⟩).toSubMeas (· zeroCoord))
      ((toProjStrat S).pointMeasurementB (encP u)).toSubMeas
  | .axis true u i => qBipartiteConsDefect (toProjStrat S).state
      ((toProjStrat S).pointMeasurementA (encP u)).toSubMeas
      (postprocess ((toProjStrat S).axisParallelMeasurementB ⟨encP u, i⟩).toSubMeas (· zeroCoord))
  | .selfConsistency u => qBipartiteConsDefect (toProjStrat S).state
      ((toProjStrat S).pointMeasurementA (encP u)).toSubMeas
      ((toProjStrat S).pointMeasurementB (encP u)).toSubMeas
  | .diag false u j v => qBipartiteConsDefect (toProjStrat S).state
      (postprocess ((toProjStrat S).diagonalMeasurementA
        ⟨encP u, fun k => if h : k.val ≤ j.val then enc (v ⟨k.val, Nat.lt_succ_of_le h⟩) else zeroCoord⟩).toSubMeas (· zeroCoord))
      ((toProjStrat S).pointMeasurementB (encP u)).toSubMeas
  | .diag true u j v => qBipartiteConsDefect (toProjStrat S).state
      ((toProjStrat S).pointMeasurementA (encP u)).toSubMeas
      (postprocess ((toProjStrat S).diagonalMeasurementB
        ⟨encP u, fun k => if h : k.val ≤ j.val then enc (v ⟨k.val, Nat.lt_succ_of_le h⟩) else zeroCoord⟩).toSubMeas (· zeroCoord))

/-- Each branch defect is at most the rejection probability of the sample. -/
theorem mdef_le (S : TensorProductStrategy (lidtGame F m d)) (s : Sample F m) :
    mdef S s ≤ 1 - acc S s.questions.1 s.questions.2 := by
  rcases s with ⟨_ | _, u, i⟩ | u | ⟨_ | _, u, j, v⟩
  · simpa [mdef, Sample.questions] using axisA_defect_le S (encP u) i
  · simpa [mdef, Sample.questions] using axisB_defect_le S (encP u) i
  · simpa [mdef, Sample.questions] using point_defect_le S (encP u)
  · have h := diagA_defect_le S ⟨encP u, fun k => if h : k.val ≤ j.val then enc (v ⟨k.val, Nat.lt_succ_of_le h⟩) else zeroCoord⟩
    rw [decP_extendLam] at h
    simpa [mdef, Sample.questions] using h
  · have h := diagB_defect_le S ⟨encP u, fun k => if h : k.val ≤ j.val then enc (v ⟨k.val, Nat.lt_succ_of_le h⟩) else zeroCoord⟩
    rw [decP_extendLam] at h
    simpa [mdef, Sample.questions] using h

/-- The MIPStarRE failure probability is the weighted sum of the branch defects over our
samples. -/
theorem failure_eq_sum (S : TensorProductStrategy (lidtGame F m d)) :
    (toProjStrat S).lowIndividualDegreeFailureProbability = ∑ s : Sample F m, s.weight * mdef S s := by
  rw [← Sample.equivSum.symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma, Sample.equivSum,
    Equiv.coe_fn_symm_mk, Sample.weight, mdef, Fintype.sum_bool]
  unfold ProjStrat.lowIndividualDegreeFailureProbability
  simp only [bipartiteConsError_uniform, Fintype.sum_prod_type, ← pointEquiv.sum_comp,
    sum_fin_fun, pointEquiv_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, MIPStarRE.LDT.IdxProjMeas.toIdxSubMeas]
  conv_rhs => enter [2, 2, 1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, 2, 2]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hw : ∀ (j : Fin m) (X : ℝ),
      1 / (6 * (m : ℝ) * (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ (j.val + 1)) * X =
        1 / (6 * (m : ℝ)) * (1 / ((Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ (j.val + 1)) * X) := by
    intro j X
    field_simp
  simp only [hw, ← Finset.mul_sum]
  ring

/-- The MIPStarRE failure probability of the induced strategy is at most the rejection
probability of the strategy in the game. -/
theorem failure_le (S : TensorProductStrategy (lidtGame F m d)) :
    (toProjStrat S).lowIndividualDegreeFailureProbability ≤ 1 - S.value := by
  rw [failure_eq_sum, one_sub_value]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (mdef_le S s) s.weight_nonneg

end MIPRE.LIDT.Bridge

end

end

/- MIPRE.Background.LIDT.Bridge.Consistency -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Bridge, part 7: consistency

Our `inconsistency μ ψ M N = 𝔼_{x∼μ} ∑_{a≠b} ⟨ψ| M^x_a ⊗ N^x_b |ψ⟩` for families of
POVMs, versus MIPStarRE's `bipartiteConsError ψ 𝒟 A B`, an average of
`max 0 (⟨A_tot ⊗ B_tot⟩ − ∑ₐ ⟨A_a ⊗ B_a⟩)` over a weighted distribution. For complete
measurements, uniform distributions, and the pure state of a strategy, the two agree once
questions and outcomes are matched along equivalences (`inconsistency_eq_bipartiteConsError`).
-/

open MIPStarRE.LDT (QuantumState ev opTensor qBipartiteConsDefect bipartiteConsError
  uniformDistribution SubMeas IdxSubMeas)
open Matrix

noncomputable section

namespace MIPRE.LIDT.Bridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- Our inconsistency of two POVM families agrees with MIPStarRE's consistency error of
two complete submeasurement families, when questions and outcomes are matched along
equivalences `qe`, `e` and the state is the pure state of a strategy. -/
theorem inconsistency_eq_bipartiteConsError (S : TensorProductStrategy (lidtGame F m d))
    {X X' α α' : Type*} [Fintype X] [Fintype X'] [DecidableEq X'] [Nonempty X'] [Fintype α]
    [DecidableEq α] [Fintype α']
    (qe : X ≃ X') (e : α ≃ α')
    (M : X → POVM α (Fin S.dA)) (N : X → POVM α (Fin S.dB))
    (A : IdxSubMeas X' α' (Fin S.dA)) (B : IdxSubMeas X' α' (Fin S.dB))
    (hA : ∀ x', (A x').total = 1) (hB : ∀ x', (B x').total = 1)
    (hM : ∀ x a, ((M x).mats a).val = (A (qe x)).outcome (e a))
    (hN : ∀ x a, ((N x).mats a).val = (B (qe x)).outcome (e a)) :
    inconsistency (uniform X) S.ψ M N =
      bipartiteConsError (toProjStrat S).state (uniformDistribution X') A B := by
  classical
  have hcard : Fintype.card X = Fintype.card X' := Fintype.card_congr qe
  unfold inconsistency uniform
  rw [bipartiteConsError_uniform]
  conv_rhs => rw [Finset.mul_sum]
  simp only [one_div, hcard]
  refine Fintype.sum_equiv qe _ _ fun x => ?_
  congr 1
  rw [qBipartiteConsDefect_eq_offDiagonal _ (toProjStrat S).isNormalized _ _ (hA _) (hB _)]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  refine Fintype.sum_equiv e _ _ fun b => ?_
  simp only [e.injective.eq_iff, hM, hN, ev_toProjStrat]
  rfl

end MIPRE.LIDT.Bridge

end

end

/- MIPRE.Background.LIDT.Bridge.Main -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Bridge, part 8: the soundness theorem in our vocabulary

The main theorem `MIPStarRE.LDT.Test.mainFormal`, applied to the induced strategy
`toProjStrat S`, produces two MIPStarRE projective measurements with outcomes in the
polynomials of individual degree at most `d`; `ofProjMeas` reads them as our projective
measurements with outcomes in `LowIndDegPoly`, and the three consistency conclusions are
transferred with `inconsistency_eq_bipartiteConsError`.
-/

open MIPStarRE.LDT (ProjMeas SubMeas IdxSubMeas ev opTensor)
open scoped MatrixOrder

noncomputable section

namespace MIPRE.LIDT.Bridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- A MIPStarRE projective measurement with polynomial outcomes, as one of our projective
measurements (over the one-element question alphabet) with outcomes in `LowIndDegPoly`. -/
def ofProjMeas {n : Type*} [Fintype n] [DecidableEq n]
    (G : ProjMeas (MIPStarRE.LDT.Polynomial (lidtParams F m d)) n) :
    ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := m) (d := d)) (Matrix n n ℂ) where
  M _ c := G.outcome (lowIndDegEquiv c)
  selfAdjoint _ c := by
    have := G.outcome_hermitian (lowIndDegEquiv c)
    simpa [Matrix.IsHermitian, Matrix.star_eq_conjTranspose] using this
  projective _ c := G.proj _
  normalized _ := by
    rw [lowIndDegEquiv.sum_comp (fun g => G.outcome g), G.sum_eq_total, G.total_eq_one]

@[simp] theorem ofProjMeas_M {n : Type*} [Fintype n] [DecidableEq n]
    (G : ProjMeas (MIPStarRE.LDT.Polynomial (lidtParams F m d)) n) (c : LowIndDegPoly) :
    (ofProjMeas G).M () c = G.outcome (lowIndDegEquiv c) := rfl

omit [DecidableEq F] in
/-- The error bounds of the two developments agree. -/
theorem mainFormalError_eq (k : ℕ) (ε : ℝ) :
    MIPStarRE.LDT.Test.mainFormalError (lidtParams F m d) k ε =
      lidtError m d (Fintype.card F) k ε := by
  unfold MIPStarRE.LDT.Test.mainFormalError lidtError
  rw [neg_div]
  try rfl

/-- The point POVMs of player A, as outcomes of the induced strategy's point measurements. -/
theorem pointPOVMA_val (S : TensorProductStrategy (lidtGame F m d)) (u : Point F m) (a : F) :
    ((pointPOVMA S u).mats a).val =
      ((toProjStrat S).pointMeasurementA (encP u)).toSubMeas.outcome (enc a) := by
  classical
  rw [pointMeasA_eq, MIPStarRE.LDT.SubMeas.postprocess_outcome]
  simp only [pointPOVMA, POVM.map, ProjectiveMeasurement.toPOVM, AddSubmonoidClass.coe_finsetSum,
    decP_encP, toProjMeas_outcome]
  refine Finset.sum_congr (Finset.filter_congr fun ans _ => ?_) fun _ _ => rfl
  exact enc_injective.eq_iff.symm

/-- The point POVMs of player B, as outcomes of the induced strategy's point measurements. -/
theorem pointPOVMB_val (S : TensorProductStrategy (lidtGame F m d)) (u : Point F m) (a : F) :
    ((pointPOVMB S u).mats a).val =
      ((toProjStrat S).pointMeasurementB (encP u)).toSubMeas.outcome (enc a) := by
  classical
  rw [pointMeasB_eq, MIPStarRE.LDT.SubMeas.postprocess_outcome]
  simp only [pointPOVMB, POVM.map, ProjectiveMeasurement.toPOVM, AddSubmonoidClass.coe_finsetSum,
    decP_encP, toProjMeas_outcome]
  refine Finset.sum_congr (Finset.filter_congr fun ans _ => ?_) fun _ _ => rfl
  exact enc_injective.eq_iff.symm

/-- Evaluation of a converted global measurement, as MIPStarRE's evaluation family. -/
theorem evalPOVM_val {n : Type*} [Fintype n] [DecidableEq n]
    (G : ProjMeas (MIPStarRE.LDT.Polynomial (lidtParams F m d)) n) (u : Point F m) (a : F) :
    ((evalPOVM (ofProjMeas G) u).mats a).val =
      (MIPStarRE.LDT.polynomialEvaluationFamily (lidtParams F m d) G.toSubMeas (encP u)).outcome
        (enc a) := by
  classical
  show _ = (MIPStarRE.LDT.postprocess G.toSubMeas fun g => g (encP u)).outcome (enc a)
  rw [MIPStarRE.LDT.SubMeas.postprocess_outcome]
  simp only [evalPOVM, POVM.map, ProjectiveMeasurement.toPOVM, AddSubmonoidClass.coe_finsetSum,
    ofProjMeas_M]
  refine Finset.sum_equiv lowIndDegEquiv (fun c => ?_) fun c _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lowIndDegEquiv_apply_encP]
  exact enc_injective.eq_iff.symm

/-- The soundness theorem, assembled from the MIPStarRE main theorem. -/
theorem soundness (S : TensorProductStrategy (lidtGame F m d)) (ε : ℝ) (hS : 1 - ε ≤ S.value)
    (k : ℕ) (hk : 400 * m * d ≤ k) (hk0 : 0 < k) :
    ∃ GA : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := m) (d := d))
        (Matrix (Fin S.dA) (Fin S.dA) ℂ),
    ∃ GB : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := m) (d := d))
        (Matrix (Fin S.dB) (Fin S.dB) ℂ),
      inconsistency (uniform (Point F m)) S.ψ (pointPOVMA S) (evalPOVM GB) ≤
          lidtError m d (Fintype.card F) k ε ∧
        inconsistency (uniform (Point F m)) S.ψ (evalPOVM GA) (pointPOVMB S) ≤
          lidtError m d (Fintype.card F) k ε ∧
        inconsistency (uniform Unit) S.ψ (fun _ => GA.toPOVM ()) (fun _ => GB.toPOVM ()) ≤
          lidtError m d (Fintype.card F) k ε := by
  have hpass : (toProjStrat S).lowIndividualDegreeFailureProbability ≤ ε :=
    (failure_le S).trans (by linarith)
  obtain ⟨GA, GB, h1, h2, h3⟩ := MIPStarRE.LDT.Test.mainFormal (lidtParams F m d)
    (toProjStrat S) ε hpass k hk hk0
  rw [mainFormalError_eq] at h1 h2 h3
  refine ⟨ofProjMeas GA, ofProjMeas GB, ?_, ?_, ?_⟩
  · rw [inconsistency_eq_bipartiteConsError S pointEquiv scalarEquiv (pointPOVMA S)
      (evalPOVM (ofProjMeas GB))
      (MIPStarRE.LDT.IdxProjMeas.toIdxSubMeas (toProjStrat S).pointMeasurementA)
      (MIPStarRE.LDT.polynomialEvaluationFamily (lidtParams F m d) GB.toSubMeas)
      (fun _ => rfl) (fun _ => GB.total_eq_one) (pointPOVMA_val S) (evalPOVM_val GB)]
    exact h1.offDiagonalBound
  · rw [inconsistency_eq_bipartiteConsError S pointEquiv scalarEquiv (evalPOVM (ofProjMeas GA))
      (pointPOVMB S)
      (MIPStarRE.LDT.polynomialEvaluationFamily (lidtParams F m d) GA.toSubMeas)
      (MIPStarRE.LDT.IdxProjMeas.toIdxSubMeas (toProjStrat S).pointMeasurementB)
      (fun _ => GA.total_eq_one) (fun _ => rfl) (evalPOVM_val GA) (pointPOVMB_val S)]
    exact h2.offDiagonalBound
  · rw [inconsistency_eq_bipartiteConsError S (Equiv.refl Unit) lowIndDegEquiv
      (fun _ => (ofProjMeas GA).toPOVM ()) (fun _ => (ofProjMeas GB).toPOVM ())
      (MIPStarRE.LDT.constSubMeasFamily GA.toSubMeas)
      (MIPStarRE.LDT.constSubMeasFamily GB.toSubMeas)
      (fun _ => GA.total_eq_one) (fun _ => GB.total_eq_one) (fun _ _ => rfl) (fun _ _ => rfl)]
    exact h3.offDiagonalBound

end MIPRE.LIDT.Bridge

end

end


