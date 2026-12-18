-- Prove2me | Definitions.hex_15.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTestModelBaseChangeCompletedLoc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTestModelBaseChangeCompletedLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:41:10.162879+00:00
-- url     : https://prove2.me/theorems/156d8820-809b-55d8-ae14-522afbe70f3b
-- title:
--   Exists Uniformised Test Model Base Change Completed Loc
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Test Model Base Change Completed Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTestModelBaseChangeCompletedLoc.lean

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendCompletion
import Definitions.hex_c1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeOfKernelInGeneratingOpenStatement
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrFractionLiftPadicAlgClosureNormLeOneIffStatement
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianOverOpenPartStatement
import Definitions.hex_c7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelValueAtPointOfOpenViaSpecSubalgebraStatement
import Definitions.hex_92.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfPullbackChainThroughSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc.TestAtPt
end GlobalTheory.Poinc.TestAtPt


