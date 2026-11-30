-- Prove2me | Definitions.hex_72.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorRestrictionSubMemIdealMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorRestrictionSubMemIdealMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:08:52.592622+00:00
-- url     : https://prove2.me/theorems/720d3b5a-d7cd-551a-8f56-c38cded491a8
-- title:
--   Taylor Restriction Sub Mem Ideal Map
-- statement:
--   Definitions and structural lemmas for Taylor Restriction Sub Mem Ideal Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorRestrictionSubMemIdealMap.lean

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AnPer
section General
variable {R H : Type} [CommRing R] [Algebra ℂ R] [CommRing H] [Algebra ℂ H]
def redCoef (π : R →ₐ[ℂ] ℂ) : R ⊗[ℂ] H →ₐ[ℂ] H :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℂ H).comp π) (AlgHom.id ℂ H) (fun _ _ ↦ Commute.all _ _)
end General
end GlobalTheory.AnPer


