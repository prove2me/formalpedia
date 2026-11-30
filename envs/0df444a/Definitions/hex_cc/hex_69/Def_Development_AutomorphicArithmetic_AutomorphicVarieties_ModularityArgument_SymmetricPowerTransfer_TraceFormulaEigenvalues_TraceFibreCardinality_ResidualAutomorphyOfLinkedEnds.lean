-- Prove2me | Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_ResidualAutomorphyOfLinkedEnds
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_ResidualAutomorphyOfLinkedEnds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:19:04.342158+00:00
-- url     : https://prove2.me/theorems/cc693d1d-3d82-5f82-b262-68d913f3fb6a
-- title:
--   Residual Automorphy Of Linked Ends
-- statement:
--   Definitions and structural lemmas for Residual Automorphy Of Linked Ends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceFibreCardinality/ResidualAutomorphyOfLinkedEnds.lean

import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_27.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceA
import Definitions.hex_b0.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FinD
import Definitions.hex_3c.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_CentFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
section
variable {Γ G V : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] {B : Base Γ G V} {s : B.Tw} {f : G → ℂ}
noncomputable def FF (s : B.Tw) (f : G → ℂ) (δ : Γ) (y : G ⧸ B.U) : ℂ := s.ker f δ y * LinearMap.trace ℂ V (B.W δ ∘ₗ s.Θ)
end


