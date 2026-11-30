-- Prove2me | Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:36:30.230807+00:00
-- url     : https://prove2.me/theorems/da205011-9a3b-5c2f-a850-d05944c64ecb
-- title:
--   Residual Irreducible Of Theorem
-- statement:
--   Definitions and structural lemmas for Residual Irreducible Of Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean

import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
def GlobalDatumResidualRepCondition (D : D7) : Prop :=
  ∀ (a : D.nd.Loc) (x : D.nd.X a), x ∈ ZgoodN D.nd D.naut a → ∀ Sig, HasParamX D.nd D.naut a x Sig →
    goodSig D.nd D.naut Sig → ∃ (ρ : G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O a))
      (ξ : G D.host.E D.nd.Om →* (D.nd.O a)ˣ), IsRepOfSig D.nd D.naut a Sig ρ ∧
      (∀ k, D.nd.l a ≠ D.host.g k → ∀ v ∈ placesOver D.host.E (D.host.g k),
        ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), ξ σ = 1) ∧
      IsRhoOf D.nd a x (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ)
def GlobalDatumDepthZeroCondition (D : D7) : Prop :=
  ∀ (a : D.nd.Loc) (x : D.nd.X a), x ∈ ZgoodN D.nd D.naut a → ∀ Sig, HasParamX D.nd D.naut a x Sig →
    ∀ (k : Fin 2) (v : D.nd.PlG k),
      (D.naut.items₂ k (D.naut.plGw k v) (isoLoc D.nd D.naut Sig (D.naut.plGw k v))).natDegree =
        D.naut.lpDim (isoLoc D.nd D.naut Sig (D.naut.plGw k v))
end Formalism.MainNotions.N


