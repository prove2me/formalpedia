-- Prove2me | Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:17:30.157484+00:00
-- url     : https://prove2.me/theorems/b8c82d73-5503-585c-942b-3ecf64431dcd
-- title:
--   Dig Abs
-- statement:
--   Definitions and structural lemmas for Dig Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/DigAbs.lean

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_44.hex_b7.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
def DigAbs (p : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (σ : Type) [Fintype σ] (g rho : σ → ℕ), (∀ v, rho v < p ^ g v) →
    (∀ be : σ →₀ ℕ, (∏ v, gamR (p ^ g v) (rho v) (be v)) ≠ 0 ∧
      padicValRat p (∏ v, gamR (p ^ g v) (rho v) (be v)) = 0) ∧
    ∀ (inv : Bool) (c : ℕ), ∃ lam : (σ →₀ ℕ) →₀ O, (∀ m ∈ lam.support, (m.sum fun _ e => e) ≤ 4 * c) ∧
      ∀ be : σ →₀ ℕ,
        geQ (vK p ((if inv then (((∏ v, gamR (p ^ g v) (rho v) (be v) : ℚ) : KK O))⁻¹
            else ((∏ v, gamR (p ^ g v) (rho v) (be v) : ℚ) : KK O)) - binomCombF (K := KK O) lam be)) (c : ℝ)
end Formalism.MainNotions.Proposition5Numerics


