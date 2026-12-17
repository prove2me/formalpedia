-- Prove2me | Definitions.hex_f9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToroidalFlagSmoothProjective
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToroidalFlagSmoothProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:59:54.649885+00:00
-- url     : https://prove2.me/theorems/f92b08b4-f595-5b07-9cb1-da9ebb045209
-- title:
--   Toroidal Flag Smooth Projective
-- statement:
--   Definitions and structural lemmas for Toroidal Flag Smooth Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ToroidalFlagSmoothProjective.lean

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_d2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationComponentIntegralSmoothProjectiv
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIntegralFlagModelOfSmoothCoefficientFiel
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbundleFrameAffineAtlas
import Definitions.hex_66.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagAtlasProjectiveEmbeddingStatement
import Definitions.hex_8b.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelProjectiveEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompHS
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FlagSmooth
open TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod
  GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.CompanionTheory.FlagSmooth


