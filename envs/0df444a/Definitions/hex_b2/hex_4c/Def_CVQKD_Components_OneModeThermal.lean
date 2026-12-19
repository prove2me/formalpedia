-- Prove2me | Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
-- name    : CVQKD_Components_OneModeThermal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:01.97117+00:00
-- url     : https://prove2.me/theorems/b24ccc0b-26bf-5dd1-bbca-57a677c17e54
-- title:
--   CVQKD definitions for Components / OneModeThermal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneModeThermal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The literal countable one-mode thermal operator in the existing occupation space, including zero ratio and convergence in the genuine trace norm. Specifically, it provides `oneModeBasis`, `oneModeBasis_eq_ket`, `oneModeBasis_inner`, `oneModeBasis_norm`, `oneOccupation`, `oneOccupation_apply`, `thermalOperator`, `thermalTerm`, `thermalTerm_integrable`, `thermalTerm_norm`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneModeThermal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneModeThermal.lean#L14-L75

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

/-! The literal countable one-mode thermal operator in the existing occupation
space, including zero ratio and convergence in the genuine trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

def oneOccupation : ℕ ≃ Occupation (Fin 1) where
  toFun k := Finsupp.single 0 k
  invFun d := d 0
  left_inv k := by simp
  right_inv d := by
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp

@[simp] theorem oneOccupation_apply (k : ℕ) : oneOccupation k 0 = k := by simp [oneOccupation]

def oneModeBasis : HilbertBasis ℕ ℂ (Space (Fin 1)) :=
  HilbertBasis.ofRepr (occupationReindex oneOccupation)

theorem oneModeBasis_eq_ket (k : ℕ) : oneModeBasis k = occupationKet (oneOccupation k) := by
  apply ext_inner_right ℂ
  intro v
  rw [← oneModeBasis.repr_apply_apply, occupationKet_inner_vector]
  rfl

@[simp] theorem oneModeBasis_inner (j k : ℕ) :
    inner ℂ (oneModeBasis j) (oneModeBasis k) = if j = k then 1 else 0 := by
  simp only [oneModeBasis_eq_ket, occupationKet_inner, oneOccupation.injective.eq_iff]

@[simp] theorem oneModeBasis_norm (k : ℕ) : ‖oneModeBasis k‖ = 1 :=
  oneModeBasis.orthonormal.norm_eq_one k

def thermalWeight (r : ℝ) (k : ℕ) : ℝ := (1 - r) * r ^ k

theorem thermalWeight_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    0 ≤ thermalWeight r k := mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0 _)

theorem thermalWeight_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (thermalWeight r) 1 := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  simpa only [thermalWeight, mul_inv_cancel₀ (sub_pos.mpr hr1).ne'] using! h

def thermalTerm (r : ℝ) (k : ℕ) : HermitianTC (Space (Fin 1)) :=
  thermalWeight r k • rankOneHermitian (oneModeBasis k)

theorem thermalTerm_positive {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Positive (thermalTerm r k) :=
  (rankOneHermitian_positive _).smul (thermalWeight_nonneg hr0 hr1 k)

theorem thermalTerm_trace (r : ℝ) (k : ℕ) : realTrace (thermalTerm r k) = thermalWeight r k := by
  simp only [thermalTerm, map_smul, rankOneHermitian_trace, oneModeBasis_norm, one_pow,
    smul_eq_mul, mul_one]

theorem thermalTerm_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ‖thermalTerm r k‖ = thermalWeight r k := by
  change traceNorm (thermalTerm r k) = _
  rw [(thermalTerm_positive hr0 hr1 k).traceNorm_eq, thermalTerm_trace]

theorem thermalTerm_integrable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (thermalTerm r) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [thermalTerm_norm hr0 hr1] using (thermalWeight_hasSum hr0 hr1).summable

def thermalOperator (r : ℝ) : HermitianTC (Space (Fin 1)) :=
  densityIntegral (thermalTerm r) Measure.count

end CVQKD.Components


