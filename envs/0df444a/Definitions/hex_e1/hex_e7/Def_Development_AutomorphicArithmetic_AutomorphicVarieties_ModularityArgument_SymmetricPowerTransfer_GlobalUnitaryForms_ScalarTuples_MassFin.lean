-- Prove2me | Definitions.hex_e1.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_MassFin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_MassFin
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:20:06.015667+00:00
-- url     : https://prove2.me/theorems/e1e7ef62-7104-51f8-b0b0-3282e6d22a82
-- title:
--   Mass Fin
-- statement:
--   Definitions and structural lemmas for Mass Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/MassFin.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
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
open NumberField IsDedekindDomain Loc Polynomial
open scoped nonZeroDivisors
section Gen
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {a b : K}
def quoH (τ : K) : (Etau K τ)ˣ →* Etau K τ where
  toFun := quo
  map_one' := by simp [quo]
  map_mul' a b := by simp only [quo, _root_.mul_inv_rev, Units.val_mul, star_mul]; ring
end Gen
section Glo
variable {F : Type} [Field F] [NumberField F]
variable {τ : F}
end Glo
end UpperTheory.V.Z.Sym.Glob


