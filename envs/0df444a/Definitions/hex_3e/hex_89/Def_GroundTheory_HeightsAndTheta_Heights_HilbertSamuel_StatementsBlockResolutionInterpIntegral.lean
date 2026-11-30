-- Prove2me | Definitions.hex_3e.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionInterpIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionInterpIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:09.0235+00:00
-- url     : https://prove2.me/theorems/3e89a396-c04a-5d60-9c9a-0b3c011fd901
-- title:
--   Statements Block Resolution Interp Integral
-- statement:
--   Definitions and structural lemmas for Statements Block Resolution Interp Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockResolutionInterpIntegral.lean

import Mathlib
import Definitions.hex_c2.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BlockResolutionMetricObjects
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
noncomputable section
def BlockResolutionInterpIntegral.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (d : HSMBlockDatum D K ι Ω) (A' : HermLine ι), A'.a = unitDeg d.k₀ → IsSmoothHerm A' →
    ((D : ℝ) + 1) * blockMetricInt d A' =
      ∑ i ∈ Finset.range (D + 1),
        mInt d.R.A
          (fun j : Fin D => if j.val < i then AnResBridge.potOf d.R A' else AnResBridge.potOf d.R d.A)
          (fun x => Real.log (A'.h (blockPt d x) / d.A.h (blockPt d x)))
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


