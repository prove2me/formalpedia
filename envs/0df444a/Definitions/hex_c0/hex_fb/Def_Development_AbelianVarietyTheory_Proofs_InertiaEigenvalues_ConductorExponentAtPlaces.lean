-- Prove2me | Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:44:20.842404+00:00
-- url     : https://prove2.me/theorems/c0fb083b-189b-46ee-80bb-3085a84d32fc
-- title:
--   Conductor Exponent At Places
-- statement:
--   Definitions and structural lemmas for Conductor Exponent At Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorExponentAtPlaces.lean

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
namespace GlobalTheory.LamTie.ExpCond
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.LamTie.ExpCond
namespace GlobalTheory.LamTie
open ExpCond
end GlobalTheory.LamTie


