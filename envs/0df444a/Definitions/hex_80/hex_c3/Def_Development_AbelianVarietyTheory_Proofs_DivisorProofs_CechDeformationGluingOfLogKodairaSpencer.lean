-- Prove2me | Definitions.hex_80.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeformationGluingOfLogKodairaSpencer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeformationGluingOfLogKodairaSpencer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:41:01.865546+00:00
-- url     : https://prove2.me/theorems/80c38ab7-c7d8-5b71-b967-6801fa101597
-- title:
--   Cech Deformation Gluing Of Log Kodaira Spencer
-- statement:
--   Definitions and structural lemmas for Cech Deformation Gluing Of Log Kodaira Spencer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDeformationGluingOfLogKodairaSpencer.lean

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_e2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberReductionTangentFramedPointStatement
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPullbackFramedTangentStatement
import Definitions.hex_df.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelationStatement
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
namespace GlobalTheory.CechTransport
end GlobalTheory.CechTransport


