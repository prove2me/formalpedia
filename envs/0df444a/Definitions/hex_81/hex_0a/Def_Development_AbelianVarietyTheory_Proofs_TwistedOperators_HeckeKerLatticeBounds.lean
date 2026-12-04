-- Prove2me | Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:17.968156+00:00
-- url     : https://prove2.me/theorems/810ada59-7fc5-5350-8b0d-307f7a1b9bec
-- title:
--   Hecke Ker Lattice Bounds
-- statement:
--   Definitions and structural lemmas for Hecke Ker Lattice Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeKerLatticeBounds.lean

import Mathlib
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLiftKer
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
set_option autoImplicit false
namespace GlobalTheory.HeckeKerIdx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
end GlobalTheory.HeckeKerIdx


