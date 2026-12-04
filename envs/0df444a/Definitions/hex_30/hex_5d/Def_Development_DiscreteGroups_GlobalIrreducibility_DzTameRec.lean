-- Prove2me | Definitions.hex_30.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTameRec
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzTameRec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:54.095994+00:00
-- url     : https://prove2.me/theorems/305d8e0c-e0f7-5866-bbf4-b24ddc4acc39
-- title:
--   Dz Tame Rec
-- statement:
--   Definitions and structural lemmas for Dz Tame Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTameRec.lean

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Definitions.hex_f7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjectiveStatement
import Definitions.hex_51.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinInertiaIsUnitAt
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootCongrOfDerivUnit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocLanglands Neutral.B1
  GlobalTheory.HeckeGal
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Tame
variable {M Ω : Type} [Field M] [NumberField M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 M)}
end Tame
end DiscreteGroups.sglob.DzType


