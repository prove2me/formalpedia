-- Prove2me | Definitions.hex_bf.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickPrincipalObjectsIsoUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickPrincipalObjectsIsoUnique
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:42:47.874798+00:00
-- url     : https://prove2.me/theorems/bf31ba68-b86e-5fe5-a1cf-769a1f029113
-- title:
--   Zarhin Trick Principal Objects Iso Unique
-- statement:
--   Definitions and structural lemmas for Zarhin Trick Principal Objects Iso Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinTrickPrincipalObjectsIsoUnique.lean

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
import Definitions.hex_9b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinPolarisationUnitKernelLeKernelStatement
import Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinPolarisationKernelLeUnitKernelStatement
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickActionsIsomorphicStatement
import Definitions.hex_15.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickBundleUniqueOfOrderLinearIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
namespace GlobalTheory.ZarhinFam
end GlobalTheory.ZarhinFam


