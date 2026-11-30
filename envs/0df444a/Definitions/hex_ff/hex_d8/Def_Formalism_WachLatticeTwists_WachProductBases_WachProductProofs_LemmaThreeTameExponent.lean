-- Prove2me | Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
-- name    : Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:53:33.260551+00:00
-- url     : https://prove2.me/theorems/ffd8c0d3-7874-45ab-9e26-aac75a148f58
-- title:
--   Lemma Three Tame Exponent
-- statement:
--   Definitions and structural lemmas for Lemma Three Tame Exponent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/LemmaThreeTameExponent.lean

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N1
open Finset
section MComps
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
def MComps (ℓ : ℕ) (x : D) : Prop :=
  ∃ m : Fin ℓ → D', (∀ j, m j ∈ N'') ∧ x = ∑ j : Fin ℓ, ε ^ (j : ℕ) • Φ (m j)
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
end MComps
end Formalism.RepresentationBoundsCohomology.N1


