-- Prove2me | Definitions.hex_7f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalStabiliserScalesRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalStabiliserScalesRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:04:53.268047+00:00
-- url     : https://prove2.me/theorems/7fc86c33-6db1-5ba0-a5ff-31b36a32abe9
-- title:
--   Unipotent Radical Stabiliser Scales Restriction
-- statement:
--   Definitions and structural lemmas for Unipotent Radical Stabiliser Scales Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalStabiliserScalesRestriction.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicMeanChangesByScalarOfTrivialActionStatement
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SourceUnip
open GlobalTheory.MixModel GlobalTheory.UnipMean
variable {D : D7} {V V' W : HSp D} {r : ℕ}
section Gen
variable {C : Matrix (Fin V.rank) (Fin r) D.host.E} {C' : Matrix (Fin V.rank) (Fin r) D.host.E}
  {L B₀ : Matrix (Fin r) (Fin V.rank) D.host.E}
end Gen
section Main
variable {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
end Main
end GlobalTheory.SourceUnip
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
end


