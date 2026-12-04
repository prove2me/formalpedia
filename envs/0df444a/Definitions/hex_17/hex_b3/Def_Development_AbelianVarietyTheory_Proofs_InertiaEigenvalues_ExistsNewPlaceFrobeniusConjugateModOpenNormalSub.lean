-- Prove2me | Definitions.hex_17.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNewPlaceFrobeniusConjugateModOpenNormalSub
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNewPlaceFrobeniusConjugateModOpenNormalSub
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:35:43.581293+00:00
-- url     : https://prove2.me/theorems/17b3c02b-45c8-5652-8e95-49140d49f67f
-- title:
--   Exists New Place Frobenius Conjugate Mod Open Normal Sub
-- statement:
--   Definitions and structural lemmas for Exists New Place Frobenius Conjugate Mod Open Normal Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNewPlaceFrobeniusConjugateModOpenNormalSub.lean

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory.ChosenPrimes
namespace GlobalTheory.NewPrimePick
end GlobalTheory.NewPrimePick


