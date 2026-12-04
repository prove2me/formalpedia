-- Prove2me | Definitions.hex_99.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:39:47.061359+00:00
-- url     : https://prove2.me/theorems/9988ce85-2eaa-5f35-92b1-e0d23af4bf23
-- title:
--   Operator Statement
-- statement:
--   Definitions and structural lemmas for Operator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/OperatorStatement.lean

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.RgFl
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)}
def evalHom (δ : G →* (X →L[ℂ] X)) (ρ : G →* (H →L[ℂ] H)) (u : X) : homIn δ ρ ⊤ →ₗ[ℂ] H where
  toFun T := T.1 u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.CompanionTheory.RgFl


