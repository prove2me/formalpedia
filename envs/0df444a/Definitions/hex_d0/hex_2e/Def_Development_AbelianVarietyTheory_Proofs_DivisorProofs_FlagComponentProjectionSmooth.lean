-- Prove2me | Definitions.hex_d0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:02:21.652642+00:00
-- url     : https://prove2.me/theorems/d02e8b93-40db-55ae-92bd-2ef4db15a6c4
-- title:
--   Flag Component Projection Smooth
-- statement:
--   Definitions and structural lemmas for Flag Component Projection Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentProjectionSmooth.lean

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_8b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPointsStatement
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeomStatement
import Definitions.hex_eb.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalSmoothLocalModelStatement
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.FlagSmooth
end GlobalTheory.FlagSmooth


