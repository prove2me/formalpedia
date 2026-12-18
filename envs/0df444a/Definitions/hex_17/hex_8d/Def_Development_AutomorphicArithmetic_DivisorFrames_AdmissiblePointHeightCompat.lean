-- Prove2me | Definitions.hex_17.hex_8d.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointHeightCompat
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointHeightCompat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:56:11.210273+00:00
-- url     : https://prove2.me/theorems/178dbfe9-e8b4-50e0-b3b4-dca139798fd5
-- title:
--   Admissible Point Height Compat
-- statement:
--   Definitions and structural lemmas for Admissible Point Height Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissiblePointHeightCompat.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_bd.hex_4d.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsUnitTriAndDiagCoeffMulEqOfCarries
import Definitions.hex_cf.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsStalkPointLift
import Definitions.hex_f3.hex_c0.Def_Development_AutomorphicArithmetic_DivisorFrames_MetricLetterHeight
import Definitions.hex_50.hex_1d.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericStalkSectionUnit
import Definitions.hex_0b.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleModelValuationAlt
import Definitions.hex_20.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleFlagValuation
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {k : Bool} {st : ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Pad.Letter Dw}
end SlopeTestRemainingChoices


