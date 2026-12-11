-- Prove2me | Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameOfFlagAt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameOfFlagAt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:34:29.585514+00:00
-- url     : https://prove2.me/theorems/673e6620-abbf-543a-80c1-28cba5708948
-- title:
--   Frame Of Flag At
-- statement:
--   Definitions and structural lemmas for Frame Of Flag At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_5a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCocycleHolds
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
namespace GlobalTheory.LocM.Cht.FamPf
section Free
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
end Free
end GlobalTheory.LocM.Cht.FamPf
namespace GlobalTheory.LocM.Cht
open GlobalTheory.LocM.Cht.FamPf
end GlobalTheory.LocM.Cht


