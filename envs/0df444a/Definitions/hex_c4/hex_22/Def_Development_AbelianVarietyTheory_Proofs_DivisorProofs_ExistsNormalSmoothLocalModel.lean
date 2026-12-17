-- Prove2me | Definitions.hex_c4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalSmoothLocalModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalSmoothLocalModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:56:19.546898+00:00
-- url     : https://prove2.me/theorems/c4228ade-815c-581c-aa79-d2bbdb1680ea
-- title:
--   Exists Normal Smooth Local Model
-- statement:
--   Definitions and structural lemmas for Exists Normal Smooth Local Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalSmoothLocalModel.lean

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEigenFrameLocalStatement
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenFrameCompatStatement
import Definitions.hex_6c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentFramePermutationStatement
import Definitions.hex_43.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrameStatement
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrameCompStatement
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormalStatement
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
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


