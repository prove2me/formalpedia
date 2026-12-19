-- Prove2me | Definitions.hex_c7.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_UnionOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_UnionOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:54:54.434482+00:00
-- url     : https://prove2.me/theorems/c7f1b0de-0a9c-5cc4-aff2-ec089b4c38be
-- title:
--   Union Of
-- statement:
--   Definitions and structural lemmas for Union Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/UnionOf.lean

import Definitions.hex_69.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_NormChar
import Definitions.hex_b9.hex_71.Def_ReciprocityTheory_Chebotarev_CyclotomicIrreducibleOfForallIsUnramifiedAt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_bc.hex_9e.Thm_Formalism_RankGapBounds_LocalQuadraticParts_pick
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V.Z.Bc
namespace UpperTheory.V.Z.Inf
section Primes
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
end Primes
section Main
open Classical in

def pick {X : Type} (sat : X → Multiset ℂˣ → Prop) (w : X) : Multiset ℂˣ :=
  if h : ∃ B, sat w B then h.choose else 0
end Main
end UpperTheory.V.Z.Inf


