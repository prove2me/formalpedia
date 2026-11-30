-- Prove2me | Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
-- name    : Formalism_PeriodIntegrals_ScalarPairDr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:49:55.477299+00:00
-- url     : https://prove2.me/theorems/cfc449c1-ff31-4838-b14a-72726b77321d
-- title:
--   Scalar Pair Dr
-- statement:
--   Definitions and structural lemmas for Scalar Pair Dr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ScalarPairDr.lean

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.ScalarPairDr
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ScalarDr (D : D7) (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
    IsRowReps D F0 what₂ → ∀ Λ ∈ what₂, ∀ x y : Carrier (PD D Λ (lf D F0) u'),
      Gval (lf D F0) x.1 ≠ 0 → Gval (lf D F0) y.1 ≠ 0 → ∀ β : (VS D).V ≃ₗ[D.host.E] (VS D).V,
        IsPair Λ (lf D F0) x.1 y.1 β (gS D) → Formalism.MainNotions.S.Lat.s0 Λ (lf D F0) x.1 y.1 β D.R.k = 1 →
          IsScalar Λ (lf D F0) x.1 y.1 β → (Dr (lf D F0) x.1 = 0 ↔ Dr (lf D F0) y.1 = 0)
end D7
end PI.ScalarPairDr


