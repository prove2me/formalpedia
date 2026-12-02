-- Prove2me | Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
-- name    : UnitaryProducts_Prose_GeneralSpectralSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:25.757419+00:00
-- url     : https://prove2.me/theorems/4bebfa5b-0476-5064-8dcc-9ae6ab8321ef
-- title:
--   General Spectral Series
-- statement:
--   Definitions and structural lemmas for General Spectral Series, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/GeneralSpectralSeries.lean

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix
open UnitaryProducts UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.Paper.UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def complexSpectralMultiplier (Ω : 𝕄) (hΩ : Ω.IsHermitian)
    (f : ℝ → ℂ) : 𝕄 →L[ℂ] 𝕄 :=
  let U : 𝕄 := hΩ.eigenvectorUnitary
  LinearMap.toContinuousLinearMap
    { toFun := fun D ↦ U * Matrix.of (fun p q ↦
        f (hΩ.eigenvalues p - hΩ.eigenvalues q) * (star U * D * U) p q) * star U
      map_add' := fun D E ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext p q
        exact mul_add _ _ _
      map_smul' := fun z D ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext p q
        exact mul_left_comm _ _ _ }
end UnitaryProducts.Paper.UnitStepsProse


