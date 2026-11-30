-- Prove2me | Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
-- name    : GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:45:18.208055+00:00
-- url     : https://prove2.me/theorems/c81b4782-1695-489c-a756-eb04231281bf
-- title:
--   Places
-- statement:
--   Definitions and structural lemmas for Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
namespace AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
def comapPrime (τ : M ≃+* M') (w' : HeightOneSpectrum (𝓞 M')) : HeightOneSpectrum (𝓞 M) :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  below M w'
def finiteCompletionMap (τ : M ≃+* M') (w' : HeightOneSpectrum (𝓞 M')) :
    (comapPrime τ w').adicCompletion M →+* w'.adicCompletion M' :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  SemiLocal.completionMap (below M w') w'
def infiniteCompletionMap (τ : M ≃+* M') (w' : InfinitePlace M') :
    (w'.comap (τ : M →+* M')).Completion →+* w'.Completion :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  algebraMap (w'.comap (algebraMap M M')).Completion w'.Completion
section Galois
variable {K : Type*} [Field K] [NumberField K] [Algebra K M]
end Galois
end AdeleBaseChange
end
end GroundTheory.Global


