-- Prove2me | Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMult
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMult
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:27:26.919873+00:00
-- url     : https://prove2.me/theorems/e5cbafe3-12d8-5f9a-9fd8-17969ea800a3
-- title:
--   Diagonal Appell Humbert Real Mult
-- statement:
--   Definitions and structural lemmas for Diagonal Appell Humbert Real Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalAppellHumbertRealMult.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_55.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealStatement
import Definitions.hex_50.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertDiagonalRealDualStatement
import Definitions.hex_f6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationIntegralStatement
import Definitions.hex_c3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpanStatement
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorusRiem
end GlobalTheory.TorusRiem


