-- Prove2me | Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:26:48.680986+00:00
-- url     : https://prove2.me/theorems/daae2357-eddf-5190-a690-375609d45774
-- title:
--   Lattice Inclusion First Factor Over Abelian Inclusion
-- statement:
--   Definitions and structural lemmas for Lattice Inclusion First Factor Over Abelian Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInclusionFirstFactorOverAbelianInclusion.lean

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_b2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
namespace GlobalTheory.MumProd
end GlobalTheory.MumProd


