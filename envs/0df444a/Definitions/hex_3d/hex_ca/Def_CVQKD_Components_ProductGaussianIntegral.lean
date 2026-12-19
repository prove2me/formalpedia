-- Prove2me | Definitions.hex_3d.hex_ca.Def_CVQKD_Components_ProductGaussianIntegral
-- name    : CVQKD_Components_ProductGaussianIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:39.745276+00:00
-- url     : https://prove2.me/theorems/3dca023c-4b63-5fbb-880c-ca055bc03ad6
-- title:
--   CVQKD definitions for Components / ProductGaussianIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ProductGaussianIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Products of the exact two-mode scalar Gaussian The Hilbert volume on the original complex Euclidean amplitude coordinates is transported to ordinary complex product volume, with no implicit scalar factor. The formulas include the empty product (`n = 0`). Specifically, it provides `integral_productTwoModeGaussian`, `euclideanPairCoordinates`, `euclideanPairCoordinates_measurePreserving`, `pairIndexEquiv`, `piPairCoordinates`, `piPairCoordinates_measurePreserving` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ProductGaussianIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ProductGaussianIntegral.lean#L18-L80

import Definitions.hex_62.hex_7a.Def_CVQKD_Components_TwoModeGaussianIntegral
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-!
# Products of the exact two-mode scalar Gaussian

The Hilbert volume on the original complex Euclidean amplitude coordinates is
transported to ordinary complex product volume, with no implicit scalar factor.
The formulas include the empty product (`n = 0`).
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Components

 def pairIndexEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun := Sum.elim (fun r => (r, 0)) (fun r => (r, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r, k⟩; fin_cases k <;> simp

 def piPairCoordinates (n : ℕ) :
    ((Fin n × Fin 2) → ℂ) ≃ᵐ (Fin n → ℂ × ℂ) :=
  (((MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin 2 => ℂ)
    (pairIndexEquiv n)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℂ))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm

 theorem piPairCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (piPairCoordinates n) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm.comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℂ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n × Fin 2 => ℂ)
        (pairIndexEquiv n)).symm)

 def euclideanPairCoordinates (n : ℕ) :
    EuclideanSpace ℂ (Fin n × Fin 2) ≃ᵐ (Fin n → ℂ × ℂ) :=
  (MeasurableEquiv.toLp 2 ((Fin n × Fin 2) → ℂ)).symm.trans (piPairCoordinates n)

 theorem euclideanPairCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (euclideanPairCoordinates n) volume volume :=
  (piPairCoordinates_measurePreserving n).comp
    (CVQKD.VirtualSymmetry.complex_volume_preserving_ofLp (Fin n × Fin 2))

/-- Exact product integral with the actual complex Euclidean Lebesgue volume.
The empty product has the same normalization on both sides. -/
theorem integral_productTwoModeGaussian (n : ℕ) (a b : Fin n → ℂ) {h : ℂ}
    (hh : ‖h‖ ^ 2 < 1) :
    (∫ α : EuclideanSpace ℂ (Fin n × Fin 2),
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (α (r, 0)) (α (r, 1))) =
      ∏ r : Fin n, (Real.pi ^ 2 / (1 - ‖h‖ ^ 2)) *
        Real.exp (‖b r‖ ^ 2 + ‖a r + h * conj (b r)‖ ^ 2 / (1 - ‖h‖ ^ 2)) := by
  have he := (euclideanPairCoordinates_measurePreserving n).integral_comp
    (euclideanPairCoordinates n).measurableEmbedding
    (fun p : Fin n → ℂ × ℂ =>
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (p r).1 (p r).2)
  change (∫ α : EuclideanSpace ℂ (Fin n × Fin 2),
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (α (r, 0)) (α (r, 1))) =
    ∫ p : Fin n → ℂ × ℂ,
      ∏ r : Fin n, twoModeGaussian (a r) (b r) h (p r).1 (p r).2 at he
  rw [he, integral_fintype_prod_volume_eq_prod
    (fun (r : Fin n) (p : ℂ × ℂ) => twoModeGaussian (a r) (b r) h p.1 p.2)]
  simp_rw [integral_twoModeGaussian _ _ hh]

end CVQKD.Components


