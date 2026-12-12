-- Prove2me | Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionToGradedModelFlatBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionToGradedModelFlatBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:30:19.578082+00:00
-- url     : https://prove2.me/theorems/5ada6ead-b908-513b-96fa-2b56f4e2dcb8
-- title:
--   Is Open Immersion To Graded Model Flat Base Change
-- statement:
--   Definitions and structural lemmas for Is Open Immersion To Graded Model Flat Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionToGradedModelFlatBaseChange.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_23.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiAffineCartierSectionGeneratingLocusAmpleStatement
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelBaseChangeStandardOpenAppSurjectiveStatement
import Definitions.hex_50.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelBaseChangeStandardOpenAppInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.Desc.OpenImmersionDescent
end GlobalTheory.Desc.OpenImmersionDescent


