-- Prove2me | Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapEqOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:31:17.956298+00:00
-- url     : https://prove2.me/theorems/04d91b68-4f2f-5670-a4e7-3cfb134c3cfa
-- title:
--   Map Eq One
-- statement:
--   Definitions and structural lemmas for Map Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapEqOne.lean

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.AlgStab
section Gen
variable {R : Type} [CommRing R] {a n : ℕ}
noncomputable def twoSide [TopologicalSpace R] [IsTopologicalRing R] (h hi : Matrix (Fin a) (Fin a) R)
    (g gi : Matrix (Fin n) (Fin n) R) (h1 : h * hi = 1) (h2 : hi * h = 1) (g1 : g * gi = 1) (g2 : gi * g = 1) :
    Matrix (Fin a) (Fin n) R ≃ₜ Matrix (Fin a) (Fin n) R where
  toFun X := h * X * g
  invFun X := hi * X * gi
  left_inv X := by
    show hi * (h * X * g) * gi = X
    rw [Matrix.mul_assoc h, ← Matrix.mul_assoc hi, h2, Matrix.one_mul, Matrix.mul_assoc, g1, Matrix.mul_one]
  right_inv X := by
    show h * (hi * X * gi) * g = X
    rw [Matrix.mul_assoc hi, ← Matrix.mul_assoc h, h1, Matrix.one_mul, Matrix.mul_assoc, g2, Matrix.mul_one]
  continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
noncomputable def famEquiv {T : Type} [Fintype T] (h hi : T → Matrix (Fin a) (Fin a) ℂ) (g gi : T → Matrix (Fin n) (Fin n) ℂ)
    (h1 : ∀ τ, h τ * hi τ = 1) (h2 : ∀ τ, hi τ * h τ = 1) (g1 : ∀ τ, g τ * gi τ = 1) (g2 : ∀ τ, gi τ * g τ = 1) :
    (T → Fin a → Fin n → ℂ) ≃L[ℝ] (T → Fin a → Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X τ => (h τ * Matrix.of (X τ) * g τ : Matrix (Fin a) (Fin n) ℂ)
      invFun := fun X τ => (hi τ * Matrix.of (X τ) * gi τ : Matrix (Fin a) (Fin n) ℂ)
      map_add' := fun X Y => by
        funext τ
        show h τ * (Matrix.of (X τ) + Matrix.of (Y τ)) * g τ = h τ * Matrix.of (X τ) * g τ + h τ * Matrix.of (Y τ) * g τ
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        funext τ
        show h τ * (c • Matrix.of (X τ)) * g τ = c • (h τ * Matrix.of (X τ) * g τ)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      left_inv := fun X => funext fun τ => (twoSide (h τ) (hi τ) (g τ) (gi τ) (h1 τ) (h2 τ) (g1 τ) (g2 τ)).left_inv (Matrix.of (X τ))
      right_inv := fun X => funext fun τ => (twoSide (h τ) (hi τ) (g τ) (gi τ) (h1 τ) (h2 τ) (g1 τ) (g2 τ)).right_inv (Matrix.of (X τ)) }
end Gen
end GlobalTheory.CompanionTheory.AlgStab


