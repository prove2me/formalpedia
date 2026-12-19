-- Prove2me | Definitions.hex_ae.hex_4f.Def_CVQKD_Discrete_Assembly_Order
-- name    : CVQKD_Discrete_Assembly_Order
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:06.150354+00:00
-- url     : https://prove2.me/theorems/ae4f2de4-17b6-5aba-ac61-242f9bed3124
-- title:
--   CVQKD definitions for Discrete / Assembly / Order
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Assembly.Order` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coherentArray`, `evalReal`, `evalReal_density`, `evalReal_smul`, `evalReal_sum`, `test_integrable` (6 declarations in total).
--
--   Mathematically, these definitions belong to the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Assembly.Order` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Order.lean#L20-L91

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def evalReal (x : H) (T : HermitianTC H) := (inner ℂ x (operator T x)).re

omit [CompleteSpace H] in
theorem evalReal_smul (x : H) (T : HermitianTC H) (a : ℝ) :
    evalReal x (a • T) = a * evalReal x T := by
  rw [evalReal,map_smul,smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

omit [CompleteSpace H] in
theorem evalReal_sum [Fintype I] (x : H) (T : I → HermitianTC H) :
    evalReal x (∑ i, T i) = ∑ i, evalReal x (T i) := by
  simp only [evalReal,map_sum,sum_apply,inner_sum,Complex.re_sum]

theorem evalReal_density [SeparableSpace H] (x : H) {g : X → HermitianTC H}
    (hi : Integrable g μ) (hp : ∀ᵐ t ∂μ, Positive (g t)) :
    evalReal x (densityIntegral g μ) = ∫ t, evalReal x (g t) ∂μ := by
  rw [evalReal,densityIntegral_operator hi hp,ambientIntegral_diagonal hi]
  rfl

variable {b : X → ℂ} {v : J → X → H}

omit [CompleteSpace H] in
theorem test_integrable (hv : ∀ j, MemLp (v j) 2 μ) (W : J → H →L[ℂ] H) :
    Integrable (fun t => ∑ j, ‖W j (v j t)‖^2) μ := by
  apply integrable_finsetSum
  intro j _
  have h := (W j).comp_memLp' (hv j)
  exact (memLp_two_iff_integrable_sq_norm h.1).mp h

def coherentArray (μ : Measure X) (b : X → ℂ) (v : J → X → H) : J → H :=
  fun j => ∫ t, b t • v j t ∂μ

end CVQKD.Discrete


