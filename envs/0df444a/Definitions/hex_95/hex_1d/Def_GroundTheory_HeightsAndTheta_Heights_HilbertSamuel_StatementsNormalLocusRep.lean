-- Prove2me | Definitions.hex_95.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:06.236427+00:00
-- url     : https://prove2.me/theorems/951d34b3-b882-59e2-829d-3870f6d3d021
-- title:
--   Statements Normal Locus Rep
-- statement:
--   Definitions and structural lemmas for Statements Normal Locus Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNormalLocusRep.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
def NormalLocusRep.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    ∃ (df : K → ℕ) (f : MRing ι), IsMultiHomog f df ∧ f ∉ mCoordIdeal y ∧
      ∀ (a : K → ℤ) (τ : ℕ), ∀ s ∈ chartLatNm y a τ, ∀ z ∈ mcPts (mCoordIdeal y),
        eval z (map (Int.castRingHom ℂ) f) ≠ 0 →
        ∃ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg ∧ IsMultiHomog h dh ∧
          (∀ k, (dg k : ℤ) = dh k + τ * a k) ∧ aeval y g = s * aeval y h ∧
          eval z (map (Int.castRingHom ℂ) h) ≠ 0
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


