-- Prove2me | Definitions.hex_14.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:32:06.969405+00:00
-- url     : https://prove2.me/theorems/1452c329-83b4-5ef6-8f92-bfde09188f79
-- title:
--   Local Model Vertical Letters Setup
-- statement:
--   Definitions and structural lemmas for Local Model Vertical Letters Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelVerticalLettersSetup.lean

import Mathlib
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLeOfClosedPoint
import Definitions.hex_d0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullbackStatement
import Definitions.hex_df.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ChainPts.PullHT
open GlobalTheory.VB (IsFrame IsVB)
end GlobalTheory.ChainPts.PullHT
namespace GlobalTheory.ChainPts.PullHT
open GlobalTheory.VB (IsFrame IsVB)
section Lat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
end Lat
end GlobalTheory.ChainPts.PullHT
namespace GlobalTheory.ChainPts.PullHT
open GlobalTheory.VB (IsFrame IsVB)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B₁ : Vert.Model O}
section Lat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
end Lat
end GlobalTheory.ChainPts.PullHT
namespace GlobalTheory.ChainPts.PullHT
open GlobalTheory.VB (IsFrame IsVB)
end GlobalTheory.ChainPts.PullHT
end


