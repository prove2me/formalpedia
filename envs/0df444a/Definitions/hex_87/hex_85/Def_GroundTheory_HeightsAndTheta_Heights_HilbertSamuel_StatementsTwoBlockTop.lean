-- Prove2me | Definitions.hex_87.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:15:32.746052+00:00
-- url     : https://prove2.me/theorems/8785c21a-5d1e-5fd9-9bc8-be9fd7e2038a
-- title:
--   Statements Two Block Top
-- statement:
--   Definitions and structural lemmas for Statements Two Block Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTwoBlockTop.lean

import Mathlib
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
def TwoBlockTop.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (I : AllFam) (x : Ix κ → Ω)
    (B : Matrix (Ix κ) (Ix κ) ℚ) (m m' : ConeMetric ℂ (Ix κ)),
    I.IsFamily → IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1) → LinearIndependent ℤ x → IsInvMat B →
    IsSmoothMetric m → (∀ z, m'.ρ (matActC B z) = m.ρ z) →
    I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x (matAct B x)) (D + 1) (fun _ => blockLine m 0) = top I x m D ∧
      I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x (matAct B x)) (D + 1) (fun _ => blockLine m' 1) =
        top I (matAct B x) m' D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


