-- Prove2me | Definitions.hex_61.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataValuationOfDifference
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LatticeDataValuationOfDifference
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:52:54.760499+00:00
-- url     : https://prove2.me/theorems/61d899a7-1106-5432-b7ad-6bde64d4b60a
-- title:
--   Lattice Data Valuation Of Difference
-- statement:
--   Definitions and structural lemmas for Lattice Data Valuation Of Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeDataValuationOfDifference.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_95.hex_60.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralSpanMembershipOfEigen
import Definitions.hex_af.hex_73.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataGivesCutAndDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
end SlopeTestRemainingChoices


