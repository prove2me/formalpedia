-- Prove2me | Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstant
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:41:54.226784+00:00
-- url     : https://prove2.me/theorems/c9097bc2-0b70-520b-8b6e-d520d2986576
-- title:
--   From Model Zero Log Constant
-- statement:
--   Definitions and structural lemmas for From Model Zero Log Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelZeroLogConstant.lean

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
namespace GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.LineNorm


