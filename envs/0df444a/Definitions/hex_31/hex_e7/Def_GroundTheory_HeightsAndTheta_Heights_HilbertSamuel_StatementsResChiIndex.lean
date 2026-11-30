-- Prove2me | Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:21:00.621102+00:00
-- url     : https://prove2.me/theorems/31e74d51-aa41-4036-856d-350ff3902ccd
-- title:
--   Statements Res Chi Index
-- statement:
--   Definitions and structural lemmas for Statements Res Chi Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResChiIndex.lean

import Mathlib
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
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
def ResChiIndex.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d d' : HSMDatum D Ω κ)
    (B : Matrix (Ix κ) (Ix κ) ℚ), IsInvMat B → d'.x = matAct B d.x →
    (∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), resGram d' n b = resGram d n fun k => matSubst B (b k)) →
    ∀ n : ℕ, resChi d' n - resChi d n = latLogIndex d.x d'.x n
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


