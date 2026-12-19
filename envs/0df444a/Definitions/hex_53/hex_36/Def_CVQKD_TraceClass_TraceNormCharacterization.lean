-- Prove2me | Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
-- name    : CVQKD_TraceClass_TraceNormCharacterization
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:10.586706+00:00
-- url     : https://prove2.me/theorems/53361e45-aab3-5cb4-a6e8-60d858ec4be3
-- title:
--   CVQKD definitions for TraceClass / TraceNormCharacterization
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormCharacterization` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The Hermitian trace norm is exactly the supremum of the ordinary matrix trace norms of all finite orthonormal compressions. The ambient Hilbert space is arbitrary and complete; no finite-dimensional or separability assumption is made. The proof uses finite square-root-column approximation. Specifically, it provides `compressedMatrix`, `finiteCompressionNorms`, `sandwichMap_adjoint_isometry`, `sandwichMap_rankOneHermitian` (4 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormCharacterization` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormCharacterization.lean#L16-L137

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

@[simp] theorem sandwichMap_rankOneHermitian (A : H →L[ℂ] G) (x : H) :
    sandwichMap A (rankOneHermitian x) = rankOneHermitian (A x) := by
  apply operator_injective
  exact congrArg (fun T : TC G => T.val) (crossMap_rankOne A A x x)

@[simp] theorem sandwichMap_adjoint_isometry (J : H →ₗᵢ[ℂ] G) (T : HermitianTC H) :
    sandwichMap J.toContinuousLinearMap.adjoint
      (sandwichMap J.toContinuousLinearMap T) = T := by
  apply operator_injective
  simp only [sandwichMap_operator, sandwich, adjoint_adjoint]
  change (J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap) ∘L operator T ∘L
    (J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap) = operator T
  rw [J.adjoint_comp_self]
  ext x
  rfl

/-- Compression into a finite orthonormal coordinate system. -/
def compressedMatrix {m : ℕ} (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H)
    (T : HermitianTC H) : Matrix (Fin m) (Fin m) ℂ :=
  matrixOf (sandwichMap J.toContinuousLinearMap.adjoint T)

/-- Values of all finite orthonormal compression trace norms, including the
zero-dimensional compression. -/
def finiteCompressionNorms (T : HermitianTC H) : Set ℝ :=
  {r | ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
    r = (compressedMatrix J T).traceNorm}

end CVQKD.TraceClass.HermitianTC


