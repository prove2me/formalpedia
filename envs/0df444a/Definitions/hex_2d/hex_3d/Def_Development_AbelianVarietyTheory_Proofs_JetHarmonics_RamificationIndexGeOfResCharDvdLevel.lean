-- Prove2me | Definitions.hex_2d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RamificationIndexGeOfResCharDvdLevel
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_RamificationIndexGeOfResCharDvdLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:24.698934+00:00
-- url     : https://prove2.me/theorems/2d3dbf0d-8a7b-538b-8074-6ab546f9e96f
-- title:
--   Ramification Index Ge Of Res Char Dvd Level
-- statement:
--   Definitions and structural lemmas for Ramification Index Ge Of Res Char Dvd Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RamificationIndexGeOfResCharDvdLevel.lean

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
namespace GlobalTheory.RunDepth
end GlobalTheory.RunDepth


