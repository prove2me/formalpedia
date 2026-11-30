-- Prove2me | Definitions.hex_34.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZRowsSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZRowsSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T06:29:16.475984+00:00
-- url     : https://prove2.me/theorems/34b96832-fb28-4246-b9e7-e11adce8e2dc
-- title:
--   Very Ample ZRows St
-- statement:
--   Definitions and structural lemmas for Very Ample ZRows St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/VeryAmpleZRowsSt.lean

import Mathlib
import Definitions.hex_11.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleCechObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
noncomputable section
universe u v w
def VeryAmpleZRows.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] (Ω : Type w) [Field Ω] [Algebra S Ω] (N : ℕ)
    (x : Fin (N + 1) → Ω) (E : Type v) [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
    (G : SubFamily S x E) (H : LineBundle S x) (r : ℕ) (h : Fin (r + 1) → Ω),
    IsVeryAmpleBy H.toSubSystem h → ∀ J : Chart h,
      (∀ I I' : Chart x, I.1 ⊆ I'.1 →
        secsOnZChart G.toSubSystem H.toSubSystem h I J ≤ secsOnZChart G.toSubSystem H.toSubSystem h I' J) ∧
      Cech.AugExact S (fun I => secsOnZChart G.toSubSystem H.toSubSystem h I J) (secsOnZ G.toSubSystem H.toSubSystem h J)
end
end GroundTheory.Heights₂.Heights.Kleiman


