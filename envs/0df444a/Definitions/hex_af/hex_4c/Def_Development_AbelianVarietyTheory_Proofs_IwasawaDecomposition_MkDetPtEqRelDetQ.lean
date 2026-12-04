-- Prove2me | Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MkDetPtEqRelDetQ
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MkDetPtEqRelDetQ
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:35:27.309451+00:00
-- url     : https://prove2.me/theorems/af4c664c-60b7-5903-a4c5-dc0c7614700a
-- title:
--   Mk Det Pt Eq Rel Det Q
-- statement:
--   Definitions and structural lemmas for Mk Det Pt Eq Rel Det Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MkDetPtEqRelDetQ.lean

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_ce.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeLatticeDeterminantClassLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.Mem.Chr.RelDet GlobalTheory.Mem.Chr.IdlFact
open GlobalTheory.CharValCompare (IsFr)
namespace GlobalTheory.Mem.Col2.DetLat
section General
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end General
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Mem.Col2.DetLat
namespace GlobalTheory.Mem.Col2
open DetLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Mem.Col2


