-- Prove2me | Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:53:34.471386+00:00
-- url     : https://prove2.me/theorems/83e35b94-8e39-5808-b3ed-307a67af0c40
-- title:
--   Leaf Kum Mu Surj Pow Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Mu Surj Pow Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf
def powCof {A : Type*} [CommRing A] (u v : A) (q : ℕ) : A := ∑ i ∈ Finset.range q, u ^ i * v ^ (q - 1 - i)
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf


