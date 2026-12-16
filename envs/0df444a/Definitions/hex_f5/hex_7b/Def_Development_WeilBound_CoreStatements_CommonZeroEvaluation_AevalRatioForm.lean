-- Prove2me | Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:49:06.052903+00:00
-- url     : https://prove2.me/theorems/f57b396a-78f7-5969-be15-21d25546646f
-- title:
--   Aeval Ratio Form
-- statement:
--   Definitions and structural lemmas for Aeval Ratio Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean

import Mathlib
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
noncomputable section
namespace ModelDimension.Read
section Point
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end Point
section Ext
variable {p : ℕ} [hp : Fact p.Prime]
end Ext
end ModelDimension.Read


