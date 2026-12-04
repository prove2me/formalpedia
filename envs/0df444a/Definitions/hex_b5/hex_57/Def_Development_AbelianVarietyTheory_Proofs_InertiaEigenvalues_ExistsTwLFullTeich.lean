-- Prove2me | Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwLFullTeich
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwLFullTeich
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:37:45.712013+00:00
-- url     : https://prove2.me/theorems/b5577a7f-e673-5798-b714-abd77f7eb1fe
-- title:
--   Exists Tw LFull Teich
-- statement:
--   Definitions and structural lemmas for Exists Tw LFull Teich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwLFullTeich.lean

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
import Definitions.hex_1a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwLFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LamTie.TrueList
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.ToricRational
open GlobalTheory.HeckeGal GlobalTheory.GalChar GlobalTheory.HeightCounting
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
end GlobalTheory.LamTie.TrueList


