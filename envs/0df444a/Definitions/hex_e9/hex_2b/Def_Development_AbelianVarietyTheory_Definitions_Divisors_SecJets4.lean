-- Prove2me | Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:41:43.516201+00:00
-- url     : https://prove2.me/theorems/e92b4f05-cb02-5502-878e-975b9bc85f74
-- title:
--   Sec Jets4
-- statement:
--   Definitions and structural lemmas for Sec Jets4, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecJets4.lean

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
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
namespace GlobalTheory.LieHt
def SecJets4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K))
  (ρ : (K →+* ℂ) → ℝ), F.IsHerm h → F.IsRho ρ →
  ∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] (x : Fin F.P₀.g → K'), x ≠ 0 → ∀ n : ℕ, 2 ≤ n →
    ∃ (K'' : Type) (_ : Field K'') (_ : NumberField K'') (_ : Algebra K' K'') (_ : Algebra K K'') (_ : IsScalarTower K K' K'')
      (h'' : HermFam K'' (Fin F.P₀.g → K'')), IsBC h h'' ∧
      JetSys h'' (latBC K'' F.lieLat) (fun i => algebraMap K' K'' (x i)) n
        (-F.falt h / 2 + (F.P₀.g : ℝ) / 4 * Real.log ((4 * n : ℕ) / (2 * Real.pi)))
        fun i σ => jetBd F.P₀.g (4 * n) i (ρ (σ.comp (algebraMap K K'')))
end GlobalTheory.LieHt


