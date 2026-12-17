-- Prove2me | Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqGenericPointOfFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqGenericPointOfFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:08.254137+00:00
-- url     : https://prove2.me/theorems/aade7bfe-ea93-5ec1-bc2c-9489c2726b38
-- title:
--   Eq Generic Point Of Finite
-- statement:
--   Definitions and structural lemmas for Eq Generic Point Of Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqGenericPointOfFinite.lean

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Definitions.hex_16.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjective
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamilyStatement
import Definitions.hex_36.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamilyDualStatement
import Definitions.hex_53.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyChernLimitStatement
import Definitions.hex_cc.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyHeightStatement
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationValuativeStatement
import Definitions.hex_5a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationUnfoldingFreeStatement
import Definitions.hex_b0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationGenericLiftStatement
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.FlagCls
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagCovDeg
variable {D : D7} (O : Setup D) (c : O.s.Comp)
end GlobalTheory.FlagCovDeg
end


