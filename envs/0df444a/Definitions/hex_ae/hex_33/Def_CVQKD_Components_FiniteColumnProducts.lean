-- Prove2me | Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
-- name    : CVQKD_Components_FiniteColumnProducts
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:54.995913+00:00
-- url     : https://prove2.me/theorems/ae332670-fb19-5f80-94ec-54866e8b25b9
-- title:
--   CVQKD definitions for Components / FiniteColumnProducts
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteColumnProducts` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite products of actual one-copy column series. Positive count integrals provide genuine trace-norm convergence without trace-class completeness. Specifically, it provides `productColumnOperator`, `productEveColumn`, `productEveColumn_integrable`, `productEveColumn_norm_hasSum`, `productEveColumn_norm_sq` (5 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteColumnProducts` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteColumnProducts.lean#L57-L79

import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {J : Type*} [Countable J]
namespace LocalInst_CVQKD_Components_FiniteColumnProducts
scoped instance : MeasurableSpace J := ⊤
end LocalInst_CVQKD_Components_FiniteColumnProducts
open scoped LocalInst_CVQKD_Components_FiniteColumnProducts

def productEveColumn (n : ℕ) (v : Fin n → J → CanonicalCopy 1) (k : Fin n → J) :
    CanonicalCopy n := copyProduct n (fun i => v i (k i))

omit [Countable J] in
theorem productEveColumn_norm_sq (n : ℕ) (v : Fin n → J → CanonicalCopy 1) (k : Fin n → J) :
    ‖productEveColumn n v k‖ ^ 2 = ∏ i, ‖v i (k i)‖ ^ 2 := copyProduct_norm_sq n _

omit [Countable J] in
theorem productEveColumn_norm_hasSum (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (hs : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) :
    HasSum (fun k => ‖productEveColumn n v k‖ ^ 2) 1 := by
  simp only [productEveColumn_norm_sq]
  simpa only [Finset.prod_const_one] using finiteProduct_hasSum_nonneg n
    (fun i k => ‖v i k‖ ^ 2) (fun _ => 1) (fun _ _ => sq_nonneg _) hs

theorem productEveColumn_integrable (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (hs : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) :
    Integrable (fun k => rankOneHermitian (productEveColumn n v k)) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [rankOneHermitian_norm] using (productEveColumn_norm_hasSum n v hs).summable

def productColumnOperator (n : ℕ) (v : Fin n → J → CanonicalCopy 1) : HermitianTC (CanonicalCopy n) :=
  densityIntegral (fun k => rankOneHermitian (productEveColumn n v k)) Measure.count

end CVQKD.Components


