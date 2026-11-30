-- Prove2me | Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:02.255568+00:00
-- url     : https://prove2.me/theorems/11494e66-1946-526a-9c62-e0dcf7849d34
-- title:
--   Phi PG0
-- statement:
--   Definitions and structural lemmas for Phi PG0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/PhiPG0.lean

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
namespace GlobalTheory.RgGu.Leib
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def PhiPG0 : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 →
    ∀ (t : ℕ) (τ : MRep k 0) (σ : GRep k (t + 1)), IsSmooth σ.ρ →
      MIso (phiN ψ (mcast (by omega : 0 + (t + 1) = (0 + t) + 1) (prodPGn τ σ))) (prodGPn (psiN τ) (gres σ))
end GlobalTheory.RgGu.Leib
end


