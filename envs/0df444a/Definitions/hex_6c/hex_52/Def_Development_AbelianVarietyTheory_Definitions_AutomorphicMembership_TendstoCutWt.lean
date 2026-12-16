-- Prove2me | Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:44:17.413487+00:00
-- url     : https://prove2.me/theorems/6c52cb9e-54bd-54d9-9834-478d4cde73bc
-- title:
--   Tendsto Cut Wt
-- statement:
--   Definitions and structural lemmas for Tendsto Cut Wt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
namespace GlobalTheory.ShFam.MetsTest
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ}
end GlobalTheory.ShFam.MetsTest


