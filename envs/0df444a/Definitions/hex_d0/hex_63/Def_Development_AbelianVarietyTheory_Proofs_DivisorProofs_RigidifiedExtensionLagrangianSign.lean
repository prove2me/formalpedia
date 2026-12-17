-- Prove2me | Definitions.hex_d0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSign
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSign
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:13.232854+00:00
-- url     : https://prove2.me/theorems/d0638826-abf6-578e-b21e-c6bdba7617cb
-- title:
--   Rigidified Extension Lagrangian Sign
-- statement:
--   Definitions and structural lemmas for Rigidified Extension Lagrangian Sign, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionLagrangianSign.lean

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.BadPt
section Der
variable {R A : Type} [CommRing R] [CommRing A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A]
  [Coalgebra.IsCocomm R A]
end Der
section Pair
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {Γ' : PDivGroup p R} {𝒜 : PDivGroup p K}
end Pair
end GlobalTheory.BadPt


