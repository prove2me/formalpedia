-- Prove2me | Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:44.397157+00:00
-- url     : https://prove2.me/theorems/97f418cf-d1f4-5a8b-bd9d-4163adb55adf
-- title:
--   Leaf Kum Sec Surj Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Sec Surj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
def LeafUnitRoot : Prop := ∀ (q : ℕ) [NeZero q] (V : Scheme.{0}), IsUnit (q : Γ(V, ⊤)) →
  ∀ b : (Γ(V, ⊤))ˣ, Presheaf.imageSieve (powGm q).hom (unitsToSec V (Additive.ofMul b)) ∈ Scheme.etaleTopology V
end LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf


