-- Prove2me | Definitions.hex_1d.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeHypersurfaceDim
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeHypersurfaceDim
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:47.505566+00:00
-- url     : https://prove2.me/theorems/1dc1bd8c-642c-5ea2-80b0-404dfdfd2015
-- title:
--   Statements Cone Hypersurface Dim
-- statement:
--   Definitions and structural lemmas for Statements Cone Hypersurface Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsConeHypersurfaceDim.lean

import Mathlib
import Definitions.hex_40.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetCover
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsGoodProj segre)
def conePullback {n e : ℕ} (Ψ : (((k : Unit) → PBlk n k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (c : MvPolynomial (Fin (e + 1)) ℂ) : MvPolynomial (Fin n) ℂ :=
  aeval (fun j => rename (fun p : Σ k : Unit, PBlk n k => p.2) (ReciprocityTheory.ChartRestriction.G.Geo.psiPoly Ψ j)) c
def ConeHypersurfaceDim.Statement : Prop :=
  ∀ (n e : ℕ) (P : Ideal (MRing (PBlk n)))
    (Ψ : (((k : Unit) → PBlk n k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (c : MvPolynomial (Fin (e + 1)) ℂ),
    IsArithVar P (e + 1) → IsGoodProj P Ψ → c ≠ 0 →
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ (complexFibreIdeal P ⊔ Ideal.span {conePullback Ψ c})) ≤
        ((e : ℕ) : WithBot ℕ∞)
end GroundTheory.Heights₂.Heights


