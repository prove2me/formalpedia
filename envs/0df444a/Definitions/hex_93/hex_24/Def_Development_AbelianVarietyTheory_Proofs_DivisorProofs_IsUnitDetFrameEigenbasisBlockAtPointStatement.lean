-- Prove2me | Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetFrameEigenbasisBlockAtPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetFrameEigenbasisBlockAtPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:45:42.180481+00:00
-- url     : https://prove2.me/theorems/93244539-c3c5-5181-849a-d8d08685ecb8
-- title:
--   Is Unit Det Frame Eigenbasis Block At Point Statement
-- statement:
--   Definitions and structural lemmas for Is Unit Det Frame Eigenbasis Block At Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetFrameEigenbasisBlockAtPointStatement.lean

import Mathlib
import Definitions.hex_3f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetFrameEigenbasisBlockAtPoint
import Mathlib
import Definitions.hex_4f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCellOfIsFrameMat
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


