-- Prove2me | Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:55.676752+00:00
-- url     : https://prove2.me/theorems/a8521583-2d4e-50a1-b36e-77922be03d57
-- title:
--   Leaf Cone Exact Pf
-- statement:
--   Definitions and structural lemmas for Leaf Cone Exact Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeExactPf.lean

import Definitions.hex_16.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiagCut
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
namespace LateralTheory.E.LeafConeExactPf
section General
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ)
end General
end LateralTheory.E.LeafConeExactPf


