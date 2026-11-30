-- Prove2me | Definitions.hex_15.hex_af.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPfExt
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPfExt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:29.107755+00:00
-- url     : https://prove2.me/theorems/15af6772-907e-5ef8-ad4f-df72a9fcd0a1
-- title:
--   Leaf Tw Pair Exists Pf Ext
-- statement:
--   Definitions and structural lemmas for Leaf Tw Pair Exists Pf Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPfExt.lean

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafTwPairExistsPf
variable (q : ℕ) (k : ℤ)
instance resKInj : (res (ZMod q) (tw q k)).IsKInjective := by
  unfold res InjectiveResolution.cochainComplex
  infer_instance
end LateralTheory.E.LeafTwPairExistsPf


