-- Prove2me | Definitions.hex_bf.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_RelEqvInjPf
-- name    : Development_EtaleCohomology_EtaleSheaves_RelEqvInjPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T16:35:17.479352+00:00
-- url     : https://prove2.me/theorems/bf5f74fc-e4ea-504b-9902-dabe9da9ef42
-- title:
--   Rel Eqv Inj Pf
-- statement:
--   Definitions and structural lemmas for Rel Eqv Inj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean

import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.RelEqvInjPf
set_option linter.unusedSectionVars false
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
abbrev pl {K L : CochainComplex C ℤ} (f : K ⟶ L) (M : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass L M n →+ CohomologyClass K M n := cpre (Cocycle.ofHom f) M n n (zero_add n)
end LateralTheory.E.RelEqvInjPf


