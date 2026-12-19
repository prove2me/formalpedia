-- Prove2me | Definitions.hex_48.hex_d3.Def_CVQKD_SecondSimplification_TracePairing
-- name    : CVQKD_SecondSimplification_TracePairing
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:19.355717+00:00
-- url     : https://prove2.me/theorems/48d37f18-b0a8-5be6-ae0b-fd0b889cd9b4
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / TracePairing
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.TracePairing` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Explicit complex trace identities behind the averaged inequality. All products are members of the existing trace-class ideal. Square-root-column polarization proves the required cyclicity with bounded outer factors. Specifically, it provides `commuting_sequential_trace_defect`, `commuting_trace_chain`, `crossMap_trace_cyclic`, `crossMap_trace_hasSum`, `crossMap_trace_polarization`, `cross_norm_polarization`, `leftTrace`, `leftTrace_commutingLeftProduct`, `leftTrace_positive_real`, `leftTrace_sandwich_commute`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.TracePairing` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/TracePairing.lean#L14-L177

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_02.hex_48.Def_CVQKD_SecondSimplification_AveragedTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich

/-! Explicit complex trace identities behind the averaged inequality.  All
products are members of the existing trace-class ideal.  Square-root-column
polarization proves the required cyclicity with bounded outer factors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_toTC_trace {R : HermitianTC H} (hR : Positive R) :
    trace (toTC R) = (realTrace R : ℂ) := by
  rw [trace_positive (toTC R) hR, positive_trace R hR]
  rfl

omit [CompleteSpace H] in
theorem cross_norm_polarization (a b : H) :
    inner ℂ b a = (1 / 4 : ℂ) *
      ((‖a + b‖ ^ 2 : ℝ) - (‖a - b‖ ^ 2 : ℝ) +
        Complex.I * (‖a + Complex.I • b‖ ^ 2 : ℝ) -
        Complex.I * (‖a - Complex.I • b‖ ^ 2 : ℝ)) := by
  rw [← inner_conj_symm, inner_eq_sum_norm_sq_div_four]
  change (starRingEnd ℂ) (((‖a + b‖ : ℂ) ^ 2 - (‖a - b‖ : ℂ) ^ 2 +
    ((‖a - Complex.I • b‖ : ℂ) ^ 2 - (‖a + Complex.I • b‖ : ℂ) ^ 2) * Complex.I) / 4) = _
  simp only [starRingEnd_apply]
  simp [Complex.ofReal_pow]
  ring

theorem crossMap_trace_polarization (A B : H →L[ℂ] H)
    {R : HermitianTC H} (hR : Positive R) :
    trace (crossMap A B (toTC R)) = (1 / 4 : ℂ) *
      ((realTrace (sandwichMap (A + B) R) : ℂ) -
        (realTrace (sandwichMap (A - B) R) : ℂ) +
        Complex.I * (realTrace (sandwichMap (A + Complex.I • B) R) : ℂ) -
        Complex.I * (realTrace (sandwichMap (A - Complex.I • B) R) : ℂ)) := by
  have he : crossMap A B (toTC R) = (1 / 4 : ℂ) •
      (toTC (sandwichMap (A + B) R) - toTC (sandwichMap (A - B) R) +
        Complex.I • toTC (sandwichMap (A + Complex.I • B) R) -
        Complex.I • toTC (sandwichMap (A - Complex.I • B) R)) := by
    apply Subtype.ext
    exact cross_polarization A B (operator R)
  have hp (C : H →L[ℂ] H) := positive_toTC_trace (sandwichMap_positive C hR)
  rw [he]
  simp only [map_smul, map_sub, map_add, smul_eq_mul, hp]

theorem crossMap_trace_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A B : H →L[ℂ] H) {R : HermitianTC H} (hR : Positive R) :
    HasSum (fun i => inner ℂ (B (CFC.sqrt (operator R) (b i)))
      (A (CFC.sqrt (operator R) (b i)))) (trace (crossMap A B (toTC R))) := by
  have h1 := Complex.hasSum_ofReal.mpr (positive_hasSum_sandwich_trace b hR (A + B))
  have h2 := Complex.hasSum_ofReal.mpr (positive_hasSum_sandwich_trace b hR (A - B))
  have h3 := Complex.hasSum_ofReal.mpr (positive_hasSum_sandwich_trace b hR (A + Complex.I • B))
  have h4 := Complex.hasSum_ofReal.mpr (positive_hasSum_sandwich_trace b hR (A - Complex.I • B))
  rw [crossMap_trace_polarization A B hR]
  apply ((((h1.sub h2).add (h3.mul_left Complex.I)).sub (h4.mul_left Complex.I)).mul_left (1/4)).congr_fun
  intro i
  simpa only [add_apply, sub_apply, smul_apply] using
    cross_norm_polarization (A (CFC.sqrt (operator R) (b i))) (B (CFC.sqrt (operator R) (b i)))

/-- Bounded/positive-trace-class cyclicity, proved rather than assumed. -/
theorem crossMap_trace_cyclic (A B : H →L[ℂ] H) {R : HermitianTC H} (hR : Positive R) :
    trace (crossMap A B (toTC R)) = trace (crossMap (B.adjoint * A) 1 (toTC R)) := by
  apply (crossMap_trace_hasSum (chosenBasis H) A B hR).unique
  apply (crossMap_trace_hasSum (chosenBasis H) (B.adjoint * A) 1 hR).congr_fun
  intro i
  change inner ℂ (B _) (A _) = inner ℂ _ (B.adjoint (A _))
  exact (adjoint_inner_right B _ _).symm

/-- The displayed product is trace class by `cross_mem`; F need only be bounded. -/
def leftTrace (F : H →L[ℂ] H) (R : HermitianTC H) : ℂ := trace (crossMap F 1 (toTC R))

theorem selfCross_trace_eq_twice_re_leftTrace (F : H →L[ℂ] H)
    {R : HermitianTC H} (hR : Positive R) :
    realTrace (selfCross F R) = 2 * (leftTrace F R).re := by
  have hs := (Complex.hasSum_re (crossMap_trace_hasSum (chosenBasis H) F 1 hR)).mul_left 2
  apply (selfCross_trace_hasSum (chosenBasis H) F hR).unique
  exact hs

theorem leftTrace_positive_real (F : H →L[ℂ] H) (hF : 0 ≤ F)
    {R : HermitianTC H} (hR : Positive R) : leftTrace F R = ((leftTrace F R).re : ℂ) := by
  have hs := Complex.hasSum_im (crossMap_trace_hasSum (chosenBasis H) F 1 hR)
  have hz : (leftTrace F R).im = 0 := by
    apply hs.unique
    convert (hasSum_zero : HasSum (fun _ : basisIndex H => (0 : ℝ)) 0) using 1
    funext i
    change (inner ℂ (CFC.sqrt (operator R) (chosenBasis H i))
      (F (CFC.sqrt (operator R) (chosenBasis H i)))).im = 0
    rw [positive_diagonal_real ((nonneg_iff_isPositive _).mp hF)]
    rfl
  apply Complex.ext <;> simp [hz]

theorem leftTrace_square_eq_sandwich (F : H →L[ℂ] H) (hF : F.adjoint = F)
    {R : HermitianTC H} (hR : Positive R) :
    leftTrace (F ^ 2) R = (realTrace (sandwichMap F R) : ℂ) := by
  have h := crossMap_trace_cyclic F F hR
  rw [hF, ← pow_two] at h
  have he : crossMap F F (toTC R) = toTC (sandwichMap F R) := rfl
  rw [he, positive_toTC_trace (sandwichMap_positive F hR)] at h
  exact h.symm

theorem leftTrace_commutingLeftProduct (F G : H →L[ℂ] H) (R : HermitianTC H)
    (hG : 0 ≤ G) (hR : Positive R) (hGR : Commute G (operator R)) :
    leftTrace F (commutingLeftProduct G R hG hR hGR) = leftTrace (F * G) R := by
  rfl

theorem leftTrace_sandwich_commute (F G : H →L[ℂ] H) (R : HermitianTC H)
    (hG : G.adjoint = G) (hGR : Commute G (operator R)) :
    leftTrace F (sandwichMap G R) = leftTrace (F * G ^ 2) R := by
  unfold leftTrace
  congr 1
  apply Subtype.ext
  change F * (G * (operator R * G.adjoint)) * (1 : H →L[ℂ] H).adjoint =
    (F * G ^ 2) * operator R * (1 : H →L[ℂ] H).adjoint
  rw [adjoint_one, mul_one, mul_one, hG, hGR.symm.eq]
  noncomm_ring

/-- Every trace in the proposed chain is an actual trace-class trace.  The
two traces of non-Hermitian products are proved real, and the squared-product
trace is identified exactly with the positive output mass. -/
theorem commuting_trace_chain (F G : H →L[ℂ] H)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    {R : HermitianTC H} (hR : Positive R) (hGR : Commute G (operator R)) :
    leftTrace (F ^ 2 * G ^ 2) R = (realTrace (sandwichMap (F * G) R) : ℂ) ∧
    leftTrace (F * G) R = ((leftTrace (F * G) R).re : ℂ) ∧
    leftTrace (F * G ^ 2) R = ((leftTrace (F * G ^ 2) R).re : ℂ) ∧
    (leftTrace (F * G ^ 2) R).re ≤ (leftTrace (F * G) R).re ∧
    realTrace (sandwichMap (F * G) R) ≤ (leftTrace (F * G ^ 2) R).re := by
  let S := commutingLeftProduct G R hG0 hR hGR
  have hS : Positive S :=
    (nonneg_iff_isPositive _).mp (Commute.mul_nonneg hG0 ((nonneg_iff_isPositive _).mpr hR) hGR)
  have hT := sandwichMap_positive G hR
  have hFa := ((nonneg_iff_isPositive _).mp hF0).isSymmetric.clm_adjoint_eq
  have hGa := ((nonneg_iff_isPositive _).mp hG0).isSymmetric.clm_adjoint_eq
  have he := leftTrace_square_eq_sandwich F hFa hT
  rw [leftTrace_sandwich_commute (F ^ 2) G R hGa hGR, sandwichMap_comp, ← mul_def] at he
  have hreal₁ := leftTrace_positive_real F hF0 hS
  rw [leftTrace_commutingLeftProduct] at hreal₁
  have hreal₂ := leftTrace_positive_real F hF0 hT
  rw [leftTrace_sandwich_commute F G R hGa hGR] at hreal₂
  have hlo := selfCross_trace_nonneg F hF0
    (commutingLeftProduct_sub_sandwich_positive G hG0 hG1 hR hGR)
  rw [selfCross_sub, map_sub, selfCross_trace_eq_twice_re_leftTrace F hS,
    selfCross_trace_eq_twice_re_leftTrace F hT, leftTrace_commutingLeftProduct,
    leftTrace_sandwich_commute F G R hGa hGR] at hlo
  have hhi := selfCross_trace_ge_twice_sandwich F hF0 hF1 hT
  rw [selfCross_trace_eq_twice_re_leftTrace F hT,
    leftTrace_sandwich_commute F G R hGa hGR, sandwichMap_comp, ← mul_def] at hhi
  exact ⟨he, hreal₁, hreal₂, by linarith, by linarith⟩

/-- The sharp homogeneous inequality consumed by the actual fibre proof,
using the complete explicit trace chain above. -/
theorem commuting_sequential_trace_defect (F G : H →L[ℂ] H)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    {R : HermitianTC H} (hR : Positive R) (hGR : Commute G (operator R)) :
    realTrace (sandwichMap (1 - F * G) R) ≤
      realTrace R - realTrace (sandwichMap (F * G) R) := by
  let S := commutingLeftProduct G R hG0 hR hGR
  have hS : Positive S :=
    (nonneg_iff_isPositive _).mp (Commute.mul_nonneg hG0 ((nonneg_iff_isPositive _).mpr hR) hGR)
  have hchain := commuting_trace_chain F G hF0 hF1 hG0 hG1 hR hGR
  have hFa := ((nonneg_iff_isPositive _).mp hF0).isSymmetric.clm_adjoint_eq
  have hGa := ((nonneg_iff_isPositive _).mp hG0).isSymmetric.clm_adjoint_eq
  have hid : sandwichMap (1 - F * G) R = R - selfCross F S + sandwichMap (F * G) R := by
    apply operator_injective
    rw [map_add, map_sub, selfCross_operator, commutingLeftProduct_operator]
    change (1 - F * G) * (operator R * (1 - F * G).adjoint) =
      operator R - (F * (G * operator R) + G * operator R * F.adjoint) +
        (F * G) * (operator R * (F * G).adjoint)
    have hFGa : (F * G).adjoint = G.adjoint * F.adjoint := adjoint_comp F G
    rw [map_sub, adjoint_one, hFGa, hFa, hGa]
    noncomm_ring [hGR.symm.left_comm]
  rw [hid, map_add, map_sub, selfCross_trace_eq_twice_re_leftTrace F hS,
    leftTrace_commutingLeftProduct]
  linarith [hchain.2.2.2.1, hchain.2.2.2.2]

end CVQKD.SecondSimplification


