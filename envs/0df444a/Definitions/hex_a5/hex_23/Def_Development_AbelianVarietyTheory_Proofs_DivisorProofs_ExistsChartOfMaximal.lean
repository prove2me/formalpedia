-- Prove2me | Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:51.594155+00:00
-- url     : https://prove2.me/theorems/a523612d-2ec5-5cf1-af84-4a092d8f8010
-- title:
--   Exists Chart Of Maximal
-- statement:
--   Definitions and structural lemmas for Exists Chart Of Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfMaximal.lean

import Mathlib
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull GlobalTheory.ShFam.Pad
namespace GlobalTheory.TestPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀}
end GlobalTheory.TestPts


