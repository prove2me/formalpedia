-- Prove2me | Definitions.hex_57.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSUnit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSUnit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:19:38.191487+00:00
-- url     : https://prove2.me/theorems/5786f92b-242f-5e66-b21c-de2a463777c7
-- title:
--   Fin SUnit
-- statement:
--   Definitions and structural lemmas for Fin SUnit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSUnit.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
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
open NumberField IsDedekindDomain Matrix
section Local
variable {K : Type} [Field K] {Δ : K}
variable (Δ) in
def scal (z : Kˣ) : DX Δ :=
  ⟨GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap K (Lsq K Δ) : K →* Lsq K Δ) z), by
    change GeneralLinearGroup.map (starRingEnd (Lsq K Δ)) _ = (wJ Δ)⁻¹ * _ * (wJ Δ)⁻¹⁻¹
    rw [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [wJ, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals (ext <;> simp [starRingEnd_apply])⟩
end Local
section Global
variable {F : Type} [Field F] [NumberField F] {Δ : F}
end Global
end UpperTheory.V.Z.Sym.Glob


