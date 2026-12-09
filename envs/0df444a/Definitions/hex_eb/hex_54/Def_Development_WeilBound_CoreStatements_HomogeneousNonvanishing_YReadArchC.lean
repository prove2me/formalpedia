-- Prove2me | Definitions.hex_eb.hex_54.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchC
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:53:41.795117+00:00
-- url     : https://prove2.me/theorems/eb54205d-0a4f-5c66-8c31-7c3634f9b3bd
-- title:
--   YRead Arch C
-- statement:
--   Definitions and structural lemmas for YRead Arch C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchC.lean

import Mathlib
import Definitions.hex_e6.hex_5a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchA
import Definitions.hex_59.hex_30.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchB
import Definitions.hex_66.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactificationCompEquivStatement
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open AlgebraicGeometry CategoryTheory
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.UnitarySelfGeneration.RA
open GlobalTheory.CompanionTheory.Ar.Rec.FinRd
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {SS : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}
end PositivityTheory.UnitarySelfGeneration.RA


