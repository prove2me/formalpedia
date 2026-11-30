-- Prove2me | Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsoLocAppendSingleton
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsoLocAppendSingleton
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:11:51.62112+00:00
-- url     : https://prove2.me/theorems/cd1b181e-b3fe-5b7f-8bac-98573e265b75
-- title:
--   Iso Loc Append Singleton
-- statement:
--   Definitions and structural lemmas for Iso Loc Append Singleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsoLocAppendSingleton.lean

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LocCongrRoad
open GlobalTheory.LiftLeaf GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
end GlobalTheory.LocCongrRoad


