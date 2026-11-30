-- Prove2me | Definitions.hex_34.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_DerLSeg
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_DerLSeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:03:26.443175+00:00
-- url     : https://prove2.me/theorems/341166ac-afb0-57e7-b14d-76f96dba1803
-- title:
--   Der LSeg
-- statement:
--   Definitions and structural lemmas for Der LSeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/DerLSeg.lean

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
namespace GlobalTheory.RgGu.Leib
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def DerLSeg : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 →
    ∀ (Δ : Segment k) (N : ℕ) (π : GRep k N), IsSmooth π.ρ → IsLSeg Δ π.ρ →
      ∀ (m n : ℕ) (hm : N = n + m),
        (¬ Δ.d ∣ m → Subsingleton (derivB ψ m (π.cast hm)).V) ∧
        (∀ (a : ℕ) (ha : a < Δ.len), m = a * Δ.d →
          IsLSeg (Zc.segHigh Δ a ha) ((derivB ψ m (π.cast hm)).tw (-(m : ℝ) / 2)).ρ) ∧
        (m = Δ.len * Δ.d → Module.rank ℂ (derivB ψ m (π.cast hm)).V = 1)
end GlobalTheory.RgGu.Leib
end


