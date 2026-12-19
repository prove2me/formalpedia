-- Prove2me | Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
-- name    : CVQKD_TraceClass_Basic
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:19.530356+00:00
-- url     : https://prove2.me/theorems/afb466f0-8e43-5889-bd83-4e525771105e
-- title:
--   CVQKD definitions for TraceClass / Basic
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Basic` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Trace class is the complex span of the finite-positive-trace cone. The inherited norm is the operator norm; no completeness or trace-norm claim is made. The saturation theorem below identifies exactly its positive cone. Specifically, it provides `TC`, `basisIndex`, `chosenBasis`, `diagonal_summable`, `finitePositive`, `operators`, `positive_diagonal_nonneg`, `positive_diagonal_norm`, `positive_diagonal_real`, `positive_diagonal_summable`, and 9 further auxiliary declarations (19 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Basic` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Basic.lean#L13-L121

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis

/-! Trace class is the complex span of the finite-positive-trace cone. The
inherited norm is the operator norm; no completeness or trace-norm claim is
made. The saturation theorem below identifies exactly its positive cone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder
namespace CVQKD.TraceClass
open CVQKD.Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def finitePositive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Set (H →L[ℂ] H) := {T | T.IsPositive ∧ positiveOperatorTrace T ≠ ∞}

def operators (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ (finitePositive H)

abbrev TC (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := operators H

def basisIndex (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  (exists_hilbertBasis (𝕜 := ℂ) (E := H)).choose

def chosenBasis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    HilbertBasis (basisIndex H) ℂ H :=
  (exists_hilbertBasis (𝕜 := ℂ) (E := H)).choose_spec.choose

omit [CompleteSpace H] in
theorem positive_diagonal_real {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    inner ℂ x (T x) = ((inner ℂ x (T x)).re : ℂ) := by
  exact hT.isSymmetric.coe_re_inner_self_apply x |>.symm

omit [CompleteSpace H] in
theorem positive_diagonal_nonneg {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    0 ≤ (inner ℂ x (T x)).re := hT.re_inner_nonneg_right x

omit [CompleteSpace H] in
theorem positive_diagonal_norm {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    ‖inner ℂ x (T x)‖ = (inner ℂ x (T x)).re := by
  conv_lhs => rw [positive_diagonal_real hT]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (positive_diagonal_nonneg hT x)]

theorem positive_diagonal_summable {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) (ht : positiveOperatorTrace T ≠ ∞) :
    Summable (fun i => inner ℂ (b i) (T (b i))) := by
  have hs := ENNReal.summable_toReal ((positiveOperatorTrace_eq_basis b hT) ▸ ht)
  simp only [ENNReal.toReal_ofReal (positive_diagonal_nonneg hT _)] at hs
  apply summable_norm_iff.mp
  simpa only [positive_diagonal_norm hT] using hs

theorem diagonal_summable {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : T ∈ operators H) :
    Summable (fun i => inner ℂ (b i) (T (b i))) := by
  induction hT using Submodule.span_induction with
  | mem T hT => exact positive_diagonal_summable b hT.1 hT.2
  | zero => simp
  | add T S _ _ ihT ihS => simpa [inner_add_right] using ihT.add ihS
  | smul c T _ ih => simpa [inner_smul_right] using ih.mul_left c

def traceIn {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℂ :=
  ∑' i, inner ℂ (b i) (T (b i))

theorem traceIn_positive {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) (ht : positiveOperatorTrace T ≠ ∞) :
    traceIn b T = ((positiveOperatorTrace T).toReal : ℂ) := by
  have hs := ENNReal.summable_toReal ((positiveOperatorTrace_eq_basis b hT) ▸ ht)
  simp only [ENNReal.toReal_ofReal (positive_diagonal_nonneg hT _)] at hs
  calc
    _ = ∑' i, ((inner ℂ (b i) (T (b i))).re : ℂ) :=
      tsum_congr fun i => positive_diagonal_real hT (b i)
    _ = ((∑' i, (inner ℂ (b i) (T (b i))).re : ℝ) : ℂ) :=
      (Complex.ofRealCLM.map_tsum hs).symm
    _ = _ := by
      congr 1
      rw [positiveOperatorTrace_eq_basis b hT,
        ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_ofReal (positive_diagonal_nonneg hT _)]

theorem traceIn_add {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T S : H →L[ℂ] H} (hT : T ∈ operators H) (hS : S ∈ operators H) :
    traceIn b (T + S) = traceIn b T + traceIn b S := by
  simp only [traceIn, add_apply, inner_add_right]
  exact (diagonal_summable b hT).tsum_add (diagonal_summable b hS)

omit [CompleteSpace H] in
theorem traceIn_smul {ι : Type*} (b : HilbertBasis ι ℂ H) (c : ℂ) (T : H →L[ℂ] H) :
    traceIn b (c • T) = c * traceIn b T := by
  simp only [traceIn, smul_apply, inner_smul_right, tsum_mul_left]

theorem traceIn_independent {ι κ : Type*} (b : HilbertBasis ι ℂ H) (d : HilbertBasis κ ℂ H)
    {T : H →L[ℂ] H} (hT : T ∈ operators H) : traceIn b T = traceIn d T := by
  induction hT using Submodule.span_induction with
  | mem T hT => rw [traceIn_positive b hT.1 hT.2, traceIn_positive d hT.1 hT.2]
  | zero => simp [traceIn]
  | add T S hT hS ihT ihS => rw [traceIn_add b hT hS, traceIn_add d hT hS, ihT, ihS]
  | smul c T _ ih => rw [traceIn_smul, traceIn_smul, ih]

/-- The complex trace on actual bounded operators in the trace-class subspace. -/
def trace : TC H →ₗ[ℂ] ℂ where
  toFun T := traceIn (chosenBasis H) T.val
  map_add' T S := traceIn_add _ T.property S.property
  map_smul' c T := traceIn_smul _ c T.val

theorem trace_eq_basis {ι : Type*} (b : HilbertBasis ι ℂ H) (T : TC H) :
    trace T = traceIn b T.val := traceIn_independent _ _ T.property

/-- Exact positive-cone saturation: no extra finite-rank witness is required. -/
theorem positive_mem_iff {T : H →L[ℂ] H} (hT : T.IsPositive) :
    T ∈ operators H ↔ positiveOperatorTrace T ≠ ∞ := by
  constructor
  · intro ht
    rw [positiveOperatorTrace_eq_basis (chosenBasis H) hT]
    have hs := (diagonal_summable (chosenBasis H) ht).norm
    simp only [positive_diagonal_norm hT] at hs
    exact hs.tsum_ofReal_ne_top
  · intro ht
    exact Submodule.subset_span ⟨hT, ht⟩

theorem trace_positive (T : TC H) (hT : T.val.IsPositive) :
    trace T = ((positiveOperatorTrace T.val).toReal : ℂ) :=
  traceIn_positive _ hT ((positive_mem_iff hT).mp T.property)

end CVQKD.TraceClass


