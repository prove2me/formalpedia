-- Prove2me | Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:42:03.266436+00:00
-- url     : https://prove2.me/theorems/867b6268-612c-525d-952b-e73ea96a0fb6
-- title:
--   Absolute Siegel
-- statement:
--   Definitions and structural lemmas for Absolute Siegel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/AbsoluteSiegel.lean

import Mathlib
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
namespace GlobalTheory.Published
def ConjInv {K : Type} [Field K] {m : ℕ} (h : HermFam K (Fin m → K)) : Prop :=
  ∀ (σ : K →+* ℂ) x y, h.form ((starRingEnd ℂ).comp σ) x y = starRingEnd ℂ (h.form σ x y)
def AbsoluteSiegel : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (h : HermFam K (Fin m → K))
  (L : Submodule (𝓞 K) (Fin m → K)), 1 ≤ m → ConjInv h → Full L → ∀ ε : ℝ, 0 < ε →
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (h' : HermFam K' (Fin m → K')) (x : Fin m → K'),
      IsBC h h' ∧ x ≠ 0 ∧ deg h L / m - Real.log m / 2 - ε ≤ deg h' (lineLat (latBC K' L) x)
end GlobalTheory.Published


