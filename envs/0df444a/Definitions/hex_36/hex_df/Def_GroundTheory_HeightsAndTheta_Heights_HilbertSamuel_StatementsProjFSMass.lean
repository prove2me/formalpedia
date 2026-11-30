-- Prove2me | Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:49:30.842819+00:00
-- url     : https://prove2.me/theorems/36df2c0e-7ff8-4270-aa98-c71a7e729196
-- title:
--   Statements Proj FSMass
-- statement:
--   Definitions and structural lemmas for Statements Proj FSMass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsProjFSMass.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def ProjFSMass.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω) (e : Fin (D + 1) → Ix κ)
    (m : ConeMetric ℂ (Ix κ)), IsProjFrame x e → IsPullFS x e m →
    ∃ Ψ : (((k : Unit) → GlobalTheory κ k) → ℂ) →ₗ[ℂ] (Fin (D + 1) → ℂ),
      IsGoodProj (ι := GlobalTheory κ) (coordIdeal ℤ x) Ψ ∧
        ptsIntegralAt (ι := GlobalTheory κ) (coordIdeal ℤ x) Ψ (purePot m D) (fun _ => 1) = (projDeg x e : ℝ)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


