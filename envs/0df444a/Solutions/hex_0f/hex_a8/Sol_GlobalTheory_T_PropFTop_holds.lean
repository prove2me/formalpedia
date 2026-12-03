-- Prove2me | solution 1 for GlobalTheory.T.PropFTop_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:53:09.276965+00:00
-- url     : https://prove2.me/submissions/b96b992f-9365-446b-aeed-e3f1b863e2dd

import Mathlib
import Definitions.hex_c5.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHolds
import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_b5.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHoldsStatement
import Theorems.hex_ef.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_propFTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PropFTop := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.propFTop | exact GlobalTheory.CompanionTheory.Ar.Flat.propFTop | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.propFTop <;> assumption)
end _root_.GlobalTheory.T
