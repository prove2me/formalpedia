-- Prove2me | Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:01.437534+00:00
-- url     : https://prove2.me/theorems/05431771-a026-5194-b916-1b173782a5d5
-- title:
--   Invariant Integral Unipotent Compact
-- statement:
--   Definitions and structural lemmas for Invariant Integral Unipotent Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
namespace GlobalTheory.GamMul.Uniq
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def ncos (N P : Subgroup G) : Set G := {g | ∃ u ∈ N, ∃ c ∈ P, g = u * c}
def dcos (N P : Subgroup G) (x : G) : Set G := {g | ∃ u ∈ N, ∃ p ∈ P, g = u * x * p}
def cj (x : G) (P : Subgroup G) : Subgroup G := P.comap (MulAut.conj x⁻¹).toMonoidHom
end
end GlobalTheory.GamMul.Uniq


