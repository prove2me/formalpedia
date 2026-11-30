-- Prove2me | Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:37.998843+00:00
-- url     : https://prove2.me/theorems/d2c57d84-27dc-5b76-8977-a5d41c4463ad
-- title:
--   Exists Smul Mem Eig
-- statement:
--   Definitions and structural lemmas for Exists Smul Mem Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
section Free
variable {K : Type} [Field K] [NumberField K]
end Free
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
def Sub (X Y : Submodule (𝓞 L) V) : Prop := ∃ c : 𝓞 L, c ≠ 0 ∧ ∀ x ∈ X, c • x ∈ Y
section Pt
variable {E Ψ : Type} [Field E] [NumberField E] (A : LinPt E L Ψ V)
end Pt
end LevelTowerAlt


