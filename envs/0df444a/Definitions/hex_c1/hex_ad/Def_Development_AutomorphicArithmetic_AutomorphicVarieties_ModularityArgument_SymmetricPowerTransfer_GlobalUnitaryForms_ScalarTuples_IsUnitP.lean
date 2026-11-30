-- Prove2me | Definitions.hex_c1.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IsUnitP
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IsUnitP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:20:47.186334+00:00
-- url     : https://prove2.me/theorems/c1adb5d8-824a-553c-ac89-2785ee7ee150
-- title:
--   Is Unit P
-- statement:
--   Definitions and structural lemmas for Is Unit P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/IsUnitP.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc Filter Topology
section Coord
variable {K : Type} [Field K] (Δ : K)
def pD : (Fin 4 → K) →ₗ[K] Matrix (Fin 2) (Fin 2) (Lsq K Δ) where
  toFun x := !![⟨x 0, x 1⟩, ⟨x 2, x 3⟩; ⟨-x 2, x 3⟩, ⟨x 0, -x 1⟩]
  map_add' x y := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c x := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp
def qD : Matrix (Fin 2) (Fin 2) (Lsq K Δ) →ₗ[K] (Fin 4 → K) where
  toFun M := ![(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im]
  map_add' x y := by
    ext i; fin_cases i <;> simp
  map_smul' c x := by
    ext i; fin_cases i <;> simp
def nD (x : Fin 4 → K) : K := x 0 ^ 2 - Δ * x 1 ^ 2 + x 2 ^ 2 - Δ * x 3 ^ 2
end Coord
end UpperTheory.V.Z.Sym.Glob


