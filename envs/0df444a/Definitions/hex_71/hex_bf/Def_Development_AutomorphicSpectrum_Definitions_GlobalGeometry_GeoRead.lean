-- Prove2me | Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:15.972095+00:00
-- url     : https://prove2.me/theorems/71bf3465-4f2b-53f2-81a6-922504baaed2
-- title:
--   Geo Read
-- statement:
--   Definitions and structural lemmas for Geo Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GeoRead.lean

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Plug
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Rec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx} {Fr : Small.GenFrame Or} {h : GenFrEx Xo c} {Z : Comp Xo c}
def GeoRead (Rd : Reading Fr h Z) : Prop :=
  letI := Small.cstAlg Or
  ∃ y' : FrPt Xo c RM.Ω, FrMap ({ Rd.φ with commutes' := Rd.φ_cst } : Om Z →ₐ[c.F] RM.Ω) (genFr h Z) y' ∧
    FrBor Rd.t y' Fr.y₀
end GlobalTheory.CompanionTheory.Ar.Plug


