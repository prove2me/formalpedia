-- Prove2me | Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T17:48:14.134616+00:00
-- url     : https://prove2.me/theorems/a7a549b7-861d-53e1-bd0d-8ea58c162a52
-- title:
--   Arthur Clozel Strong TC
-- statement:
--   Definitions and structural lemmas for Arthur Clozel Strong TC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/ArthurClozelStrongTC.lean

import Mathlib
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open UpperTheory.V.Published
namespace GlobalTheory.Published
def ArthurClozelStrongTC : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M]
    [IsGalois K M], (Module.finrank K M).Prime → ∀ (a : ℕ), 1 ≤ a → ∀ π : CuspSub K a,
    (∀ η : HChar K, IsNormChar M η → ¬ SelfTw (CG.mk π).HasSat η) → ∃ P : CuspSub M a, GalCut.IsLift π P
end GlobalTheory.Published
end


