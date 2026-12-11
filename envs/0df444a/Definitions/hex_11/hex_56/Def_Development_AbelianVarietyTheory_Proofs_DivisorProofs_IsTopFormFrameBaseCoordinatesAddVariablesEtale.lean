-- Prove2me | Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopFormFrameBaseCoordinatesAddVariablesEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopFormFrameBaseCoordinatesAddVariablesEtale
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:13:53.114996+00:00
-- url     : https://prove2.me/theorems/1156e927-c4cb-5316-9457-e05d18893e49
-- title:
--   Is Top Form Frame Base Coordinates Add Variables Etale
-- statement:
--   Definitions and structural lemmas for Is Top Form Frame Base Coordinates Add Variables Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopFormFrameBaseCoordinatesAddVariablesEtale.lean

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_b3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKaehlerBasisDifferentialsOfTopFormFrameStatement
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMvPolynomialEval2HomRestrictSmallerAffinesStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TopFrameEt
open GlobalTheory.TopForm
end GlobalTheory.TopFrameEt


