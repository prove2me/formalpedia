-- Prove2me | Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDifferentialKernelZeroGerms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDifferentialKernelZeroGerms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:51.280325+00:00
-- url     : https://prove2.me/theorems/0952dbd6-be31-5ec4-af9b-a969287cf775
-- title:
--   Eq Zero Of Differential Kernel Zero Germs
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Differential Kernel Zero Germs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDifferentialKernelZeroGerms.lean

import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_69.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLineBundleSectionsProjectiveOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
namespace GlobalTheory.KerGermInj
open GlobalTheory.AbLaw
end GlobalTheory.KerGermInj


