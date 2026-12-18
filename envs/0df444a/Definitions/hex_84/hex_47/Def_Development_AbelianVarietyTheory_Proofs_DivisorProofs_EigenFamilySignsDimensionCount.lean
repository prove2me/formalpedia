-- Prove2me | Definitions.hex_84.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilySignsDimensionCount
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilySignsDimensionCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:30:45.619643+00:00
-- url     : https://prove2.me/theorems/8447e4b5-5fc8-5fb5-8bb0-1fafd9443b98
-- title:
--   Eigen Family Signs Dimension Count
-- statement:
--   Definitions and structural lemmas for Eigen Family Signs Dimension Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFamilySignsDimensionCount.lean

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
import Definitions.hex_95.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilyRelabelledSignsStatement
import Definitions.hex_35.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabellingStatement
import Definitions.hex_6f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionLambdaStatement
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminantStatement
import Definitions.hex_ab.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClassStatement
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TwoLat
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RelabDR
end GlobalTheory.RelabDR
end


