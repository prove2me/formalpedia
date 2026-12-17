-- Prove2me | Definitions.hex_01.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelFibreSpecializationChain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelFibreSpecializationChain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:51:12.866222+00:00
-- url     : https://prove2.me/theorems/01387960-9635-540a-b112-b9ca71de57ee
-- title:
--   Semiabelian Model Fibre Specialization Chain
-- statement:
--   Definitions and structural lemmas for Semiabelian Model Fibre Specialization Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianModelFibreSpecializationChain.lean

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZHAbove
import Definitions.hex_0e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePreconnected
import Definitions.hex_ed.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoMorphismRestrictOfIsHomIdStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.SpecChain
end GlobalTheory.SpecChain
namespace GlobalTheory.SpecChain
end GlobalTheory.SpecChain


