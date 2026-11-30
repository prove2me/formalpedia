-- Prove2me | Definitions.hex_4b.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_NormPosPart
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_NormPosPart
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:31:11.70959+00:00
-- url     : https://prove2.me/theorems/4bbd8a11-d797-5d33-b358-b711b9be4786
-- title:
--   Norm Pos Part
-- statement:
--   Definitions and structural lemmas for Norm Pos Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/NormPosPart.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_4d.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGLand
import Definitions.hex_d8.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGModel
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_HsHasse
import Definitions.hex_5a.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_HsLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix QuadraticAlgebra
namespace UpperTheory.V.Z.Sym.Glob
open Loc
section Gram
variable {K : Type} [Field K] {Δ τ : K}
end Gram
section Main
variable {F : Type} [Field F] [NumberField F]
end Main
end UpperTheory.V.Z.Sym.Glob


