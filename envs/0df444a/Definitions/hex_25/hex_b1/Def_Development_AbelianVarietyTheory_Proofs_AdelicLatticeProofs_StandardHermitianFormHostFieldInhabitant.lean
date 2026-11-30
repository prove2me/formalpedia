-- Prove2me | Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:43.713065+00:00
-- url     : https://prove2.me/theorems/25b14d9c-1311-56a6-8610-772dc51dc60c
-- title:
--   Standard Hermitian Form Host Field Inhabitant
-- statement:
--   Definitions and structural lemmas for Standard Hermitian Form Host Field Inhabitant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.UnRep.StdInhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.UnRep.StdInhab


