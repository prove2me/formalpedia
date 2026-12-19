-- Prove2me | Definitions.hex_02.hex_48.Def_CVQKD_SecondSimplification_AveragedTrace
-- name    : CVQKD_SecondSimplification_AveragedTrace
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:27.713103+00:00
-- url     : https://prove2.me/theorems/024892b8-9727-5f49-8ee4-8866a19174b7
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / AveragedTrace
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.AveragedTrace` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The sharp homogeneous trace estimate for two positive contractions when the second one commutes with the input state. Square-root columns provide the trace pairing; no positivity of an arbitrary product is asserted. Specifically, it provides `commutingLeftProduct`, `commutingLeftProduct_operator`, `commutingLeftProduct_sub_sandwich_positive`, `selfCross`, `selfCross_operator`, `selfCross_sub`, `selfCross_trace_ge_twice_sandwich`, `selfCross_trace_hasSum`, `selfCross_trace_nonneg` (9 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.AveragedTrace` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/AveragedTrace.lean#L15-L102

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The sharp homogeneous trace estimate for two positive contractions when
the second one commutes with the input state.  Square-root columns provide
the trace pairing; no positivity of an arbitrary product is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hermitian cross term `F R + R F*`, constructed by real polarization.
All three terms are actual trace-class sandwiches. -/
def selfCross (F : H →L[ℂ] H) (R : HermitianTC H) : HermitianTC H :=
  sandwichMap (1 + F) R - R - sandwichMap F R

theorem selfCross_operator (F : H →L[ℂ] H) (R : HermitianTC H) :
    operator (selfCross F R) = F * operator R + operator R * F.adjoint := by
  change (1 + F) * (operator R * (1 + F).adjoint) - operator R -
    F * (operator R * F.adjoint) = _
  rw [map_add, adjoint_one]
  noncomm_ring

theorem selfCross_sub (F : H →L[ℂ] H) (R S : HermitianTC H) :
    selfCross F (R - S) = selfCross F R - selfCross F S := by
  simp only [selfCross, map_sub]
  abel

/-- Absolute convergence and exact trace pairing from positive square-root
columns.  This is valid without a trace-class hypothesis on the filter. -/
theorem selfCross_trace_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (F : H →L[ℂ] H) {R : HermitianTC H} (hR : Positive R) :
    HasSum (fun i => 2 * (inner ℂ (CFC.sqrt (operator R) (b i))
      (F (CFC.sqrt (operator R) (b i)))).re) (realTrace (selfCross F R)) := by
  have h := ((positive_hasSum_sandwich_trace b hR (1 + F)).sub
    (positive_hasSum_sqrt_columns b hR)).sub (positive_hasSum_sandwich_trace b hR F)
  simp only [selfCross, map_sub]
  apply h.congr_fun
  intro i
  simp only [add_apply, one_def, id_apply]
  rw [norm_add_sq (𝕜 := ℂ)]
  ring_nf
  rfl

/-- A positive bounded filter has a nonnegative real trace pairing with a
positive trace-class state.  The Hermitian cross operator need not be positive. -/
theorem selfCross_trace_nonneg (F : H →L[ℂ] H) (hF : 0 ≤ F)
    {R : HermitianTC H} (hR : Positive R) :
    0 ≤ realTrace (selfCross F R) := by
  rw [← (selfCross_trace_hasSum (chosenBasis H) F hR).tsum_eq]
  apply tsum_nonneg
  intro i
  exact mul_nonneg (by norm_num)
    (((nonneg_iff_isPositive F).mp hF).re_inner_nonneg_right _)

/-- The second trace-pairing comparison is precisely `F squared <= F`. -/
theorem selfCross_trace_ge_twice_sandwich (F : H →L[ℂ] H)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) {R : HermitianTC H} (hR : Positive R) :
    2 * realTrace (sandwichMap F R) ≤ realTrace (selfCross F R) := by
  have hF := (nonneg_iff_isPositive F).mp hF0
  have hs : F ^ 2 ≤ F := by
    simpa using CStarAlgebra.pow_antitone hF0 hF1 (show 1 ≤ 2 by decide)
  have hp := (nonneg_iff_isPositive _).mp (sub_nonneg.mpr hs)
  apply hasSum_le _ ((positive_hasSum_sandwich_trace (chosenBasis H) hR F).mul_left 2)
    (selfCross_trace_hasSum (chosenBasis H) F hR)
  intro i
  have hi := hp.re_inner_nonneg_right (CFC.sqrt (operator R) (chosenBasis H i))
  change 0 ≤ (inner ℂ _ ((F - F ^ 2) _)).re at hi
  simp only [sub_apply, inner_sub_right, Complex.sub_re,
    ← norm_sq_apply_selfAdjoint F hF.isSymmetric.clm_adjoint_eq] at hi
  linarith

/-- A commuting positive bounded/trace-class product is genuinely positive
and trace class, by the existing two-sided ideal and positive-cone saturation. -/
def commutingLeftProduct (G : H →L[ℂ] H) (R : HermitianTC H)
    (hG : 0 ≤ G) (hR : Positive R) (hGR : Commute G (operator R)) : HermitianTC H :=
  ofPositive ⟨G * operator R, by
    change G ∘L operator R ∈ operators H
    simpa only [one_def, adjoint_id, comp_id] using
      cross_mem G (1 : H →L[ℂ] H) (operator_mem R)⟩
    ((nonneg_iff_isPositive _).mp
      (Commute.mul_nonneg hG ((nonneg_iff_isPositive _).mpr hR) hGR))

theorem commutingLeftProduct_operator (G : H →L[ℂ] H) (R : HermitianTC H)
    (hG : 0 ≤ G) (hR : Positive R) (hGR : Commute G (operator R)) :
    operator (commutingLeftProduct G R hG hR hGR) = G * operator R := rfl

theorem commutingLeftProduct_sub_sandwich_positive (G : H →L[ℂ] H)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) {R : HermitianTC H} (hR : Positive R)
    (hGR : Commute G (operator R)) :
    Positive (commutingLeftProduct G R hG0 hR hGR - sandwichMap G R) := by
  have hs : G ^ 2 ≤ G := by
    simpa using CStarAlgebra.pow_antitone hG0 hG1 (show 1 ≤ 2 by decide)
  have hGa := ((nonneg_iff_isPositive _).mp hG0).isSymmetric.clm_adjoint_eq
  have hp := Commute.mul_nonneg (sub_nonneg.mpr hs)
    ((nonneg_iff_isPositive _).mpr hR) (hGR.sub_left (hGR.pow_left 2))
  change (G * operator R - G * (operator R * G.adjoint)).IsPositive
  rw [hGa, hGR.symm.eq, ← mul_assoc, ← pow_two, ← sub_mul]
  exact (nonneg_iff_isPositive _).mp hp

end CVQKD.SecondSimplification


