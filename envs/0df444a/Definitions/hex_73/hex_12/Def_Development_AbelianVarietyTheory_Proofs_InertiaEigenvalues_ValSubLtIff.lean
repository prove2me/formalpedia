-- Prove2me | Definitions.hex_73.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValSubLtIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValSubLtIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:45.448325+00:00
-- url     : https://prove2.me/theorems/73128310-6d28-5b07-ad96-0b707fc79708
-- title:
--   Val Sub Lt Iff
-- statement:
--   Definitions and structural lemmas for Val Sub Lt Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValSubLtIff.lean

import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_57.hex_8b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalArtinExists_37bafa3bb51b2c3b
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.DelEps.WeilRes
open Pointwise
variable {Ω : Type} [Field Ω]
section Res
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 L)}
end Res
end GlobalTheory.DelEps.WeilRes


