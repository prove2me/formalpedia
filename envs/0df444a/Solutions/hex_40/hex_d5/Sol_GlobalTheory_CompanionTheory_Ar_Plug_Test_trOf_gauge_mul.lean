-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.Test.trOf_gauge_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:14.748967+00:00
-- url     : https://prove2.me/submissions/ef64d0d9-b4e7-474e-864b-96ade014f81f

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Theorems.hex_39.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Test_gauge_ne_zero
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Test
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CompanionTheory.Ar.Rec
attribute [-instance] GlobalTheory.CompHt.fintypePsi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx} {Fr : Small.GenFrame Or} {h : GenFrEx Xo c} {Z : Comp Xo c}
namespace GlobalTheory.CompanionTheory.Ar.Plug.Test
theorem _root_.solution (Rd : Reading Fr h Z) (u : GlobalTheory.AllWt.Weight Dw) (a : Om Z) :
    trOf Rd u (gauge Rd u * Rd.φ a) = Or.Fl.deg • a := by
  letI := Rd.φ.toAlgebra
  unfold trOf
  rw [mul_div_cancel_left₀ _ (gauge_ne_zero Rd u), ← Rd.deg]
  exact Algebra.trace_algebraMap a
end GlobalTheory.CompanionTheory.Ar.Plug.Test
