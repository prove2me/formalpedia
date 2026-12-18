-- Prove2me | Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapEpsMulOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapEpsMulOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:22:42.175323+00:00
-- url     : https://prove2.me/theorems/80a8c502-a4ba-574c-b3c3-93c2d5c6322d
-- title:
--   Sp Map Eps Mul One
-- statement:
--   Definitions and structural lemmas for Sp Map Eps Mul One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapEpsMulOne.lean

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull GlobalTheory.LieMet
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChainPts.SysB.FormAct
section Tan
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open scoped MonObj
end Tan
end GlobalTheory.ChainPts.SysB.FormAct
end


