-- Prove2me | Definitions.hex_2c.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HeckeCharacterEqualityOfRealisation
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HeckeCharacterEqualityOfRealisation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:10:23.081053+00:00
-- url     : https://prove2.me/theorems/2c75fc8e-a1c9-5b89-8d70-9fcf5788066d
-- title:
--   Hecke Character Equality Of Realisation
-- statement:
--   Definitions and structural lemmas for Hecke Character Equality Of Realisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/HeckeCharacterEqualityOfRealisation.lean

import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthCharacterEquality
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeckeCharacterEquality
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
def _root_.UpperTheory.GalS.HeckeCharacterEqualityOfRealisation : Prop :=
  ∀ D : D7, Formalism.MainNotions.SumRepresentations.admitted D → ∀ (i : D.nd.Loc) (χ χ' : D.naut.CG 1) (s : ℝ)
    (ρ : G D.host.E D.nd.Om →* GL (Fin 1) (Qbar (D.nd.l i))),
    (∀ w, w ∉ placesOver D.host.E (D.nd.l i) →
      UpperTheory.GalS.RelW D.nd D.naut (D.naut.wdOf i ρ w) (D.naut.lpTw (D.naut.locG χ w) s)) →
    (∀ w, w ∉ placesOver D.host.E (D.nd.l i) → D.naut.wdOf i ρ w = D.naut.lpTw (D.naut.locG χ' w) s) →
    χ = χ'
end GlobalTheory.HeckeCharacterEquality
end


