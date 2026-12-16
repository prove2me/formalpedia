-- Prove2me | Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSurfaceFlagCoverExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSurfaceFlagCoverExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:29:15.612226+00:00
-- url     : https://prove2.me/theorems/948d9f43-845f-50b3-a4a9-9756a116e7bb
-- title:
--   Projective Surface Flag Cover Exists
-- statement:
--   Definitions and structural lemmas for Projective Surface Flag Cover Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveSurfaceFlagCoverExists.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_e9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubbundleKernelOfLocallyPrincipal
import Definitions.hex_b4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImagePrincipalOfEffCartier
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointNotMemSupportCokernelOfNeZero
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSurfaceNonzeroLineQuotientStatement
import Definitions.hex_d8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurfaceAlterationEffectiveCartierStatement
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMulStatement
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
namespace GlobalTheory.FlagCover
end GlobalTheory.FlagCover


