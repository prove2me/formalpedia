-- Prove2me | Definitions.hex_cd.hex_60.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe
-- name    : Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:15.862702+00:00
-- url     : https://prove2.me/theorems/cd608420-09e5-45f2-bc3c-ce31d6db6336
-- title:
--   Length Map Quot Le
-- statement:
--   Definitions and structural lemmas for Length Map Quot Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/LengthMapQuotLe.lean

import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Definitions.hex_ae.hex_97.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthEqKerAddRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG Formalism.NG.IdempotentNormalFormsRhoFacts
section PsiY
variable {O A T' G : Type*} [CommRing O] [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G]
  {M : Type*} [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M]
def psiY (r : G →* A) (χ : G →* T'ˣ) (E e₁ : A) (δ : T') {ι : Type*} [DecidableEq ι]
    (D : ι → Subgroup G) (j : ι → ℕ) (Kc : ∀ l, Fin (j l) → G → A) (k0 : ι → G → A)
    (φ : ColNNJ r χ E e₁ δ D j Kc k0 →ₗ[A] M) : Ymod r χ E →ₗ[O] M :=
  (φ ∘ₗ (Submodule.mkQ _) ∘ₗ (LinearMap.inl A (Ymod r χ E) _)).restrictScalars O
end PsiY
end Formalism.RepresentationBoundsCohomology.BR


