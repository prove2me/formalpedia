-- Prove2me | Definitions.hex_42.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MulClassBasisRight
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MulClassBasisRight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:51:56.207079+00:00
-- url     : https://prove2.me/theorems/42898772-5a3e-5553-8370-2a951cc2d933
-- title:
--   Mul Class Basis Right
-- statement:
--   Definitions and structural lemmas for Mul Class Basis Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MulClassBasisRight.lean

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
namespace PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GrothendieckAssociativity
end GrothendieckAssociativity
open GrothendieckAssociativity
variable (k)
end PositivityTheory.Groth


