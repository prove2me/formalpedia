-- Prove2me | Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocallyHolomorphicPeriodsFamily
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocallyHolomorphicPeriodsFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:47:41.369261+00:00
-- url     : https://prove2.me/theorems/badc63b4-fcc4-5ae3-b782-7a7791408df7
-- title:
--   Exists Locally Holomorphic Periods Family
-- statement:
--   Definitions and structural lemmas for Exists Locally Holomorphic Periods Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocallyHolomorphicPeriodsFamily.lean

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open Filter GlobalTheory.HolHom
namespace GlobalTheory.ShFam.HorLift
section General
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {g : ℕ} {e : Fin g ≃ Letter Dw}
end GlobalTheory.ShFam.HorLift


