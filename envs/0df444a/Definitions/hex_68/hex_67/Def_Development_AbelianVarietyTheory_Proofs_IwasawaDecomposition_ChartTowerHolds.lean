-- Prove2me | Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T16:24:13.811972+00:00
-- url     : https://prove2.me/theorems/68671a79-8fb6-5146-bc8c-44603c1f09e5
-- title:
--   Chart Tower Holds
-- statement:
--   Definitions and structural lemmas for Chart Tower Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTowerHolds.lean

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_6f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHoldsStatement
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHoldsStatement
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.Ex GlobalTheory.FullPoint MonObj
open scoped CategoryTheory.Obj
namespace GlobalTheory.LocM.Tower
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
section Model
variable {l : Geo.Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
end Model
variable {Xo : ∀ l : Geo.Tor.Level H, Moduli D l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
end GlobalTheory.LocM.Tower


